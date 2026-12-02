defmodule LynxTest do
  use ExUnit.Case, async: true

  import Lynx.Lean, only: [sigil_LEAN: 2]

  describe "verify/3" do
    @tag :tmp_dir
    test "verifies laws about a module compiled in memory", %{tmp_dir: tmp_dir} do
      {:module, _module, binary, _} =
        defmodule Laws do
          @compile :debug_info

          def checked, do: identity(true)
          def another, do: true
          def unused, do: make_ref()

          defp identity(value), do: value
        end

      laws = [
        %{name: {:checked, []}, ensures: :checked, proof: "rfl"},
        %{name: {:another, []}, ensures: :another, proof: ~LEAN"exact «checked/0»"}
      ]

      assert [
               %{
                 status: :ok,
                 diagnostics: [],
                 module: "Elixir.LynxTest.Laws",
                 file: file,
                 time_ms: time,
                 cached: cached
               },
               %{status: :ok, diagnostics: [], module: "Elixir.LynxTest.Laws._laws", file: file}
             ] = Lynx.verify(binary, laws, debug_dir: tmp_dir, debug: :lean)

      source = File.read!(Path.join(tmp_dir, "Elixir/LynxTest/Laws.lean"))
      laws = File.read!(Path.join(tmp_dir, "Elixir/LynxTest/Laws/_laws.lean"))

      assert file == __ENV__.file
      assert is_integer(time) and time >= 0
      assert is_boolean(cached)
      assert laws =~ "«checked/0»"
      assert laws =~ "«another/0»"
      assert source =~ "«identity/1»"
      refute source =~ "«unused/0»"
    end

    @tag :tmp_dir
    test "verifies laws with termination suffix options", %{tmp_dir: tmp_dir} do
      {:module, module, binary, _} =
        defmodule TerminationSuffix do
          @compile :debug_info

          def increment(value) when is_integer(value), do: increment(value + 1)
          def increment(_value), do: true

          def stops_requires(value), do: is_atom(value)
          def stops_ensures(value), do: increment(value)
        end

      laws = [
        %{
          name: {:stops, [Lynx.var(:value)]},
          requires: :stops_requires,
          ensures: :stops_ensures,
          proof: ~LEAN"""
          cases value <;> simp [«stops_requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops_ensures/1», «increment/1».eq_def]
          """
        }
      ]

      suffix = ~LEAN"""
      partial_fixpoint monotonicity by
        intro f g h n
        cases n <;> simp
        all_goals first | exact h _ | exact Lean.Order.PartialOrder.rel_refl
      """

      assert [%{status: :ok, diagnostics: []}, %{status: :ok, diagnostics: []}] =
               Lynx.verify(binary, laws,
                 termination_suffixes: %{{module, :increment, 1} => suffix},
                 debug_dir: tmp_dir,
                 debug: :lean
               )

      path = Path.join([tmp_dir | String.split(Atom.to_string(module), ".")]) <> ".lean"
      assert File.read!(path) =~ "partial_fixpoint monotonicity by"
    end

    test "reports proof failures at the location of their Lean source" do
      {:module, _module, binary, _} =
        defmodule Failing do
          @compile :debug_info
          def falsehood, do: false
        end

      line = __ENV__.line + 1
      proof = ~LEAN"exact ("

      assert [
               %{status: :ok},
               %{status: :error, diagnostics: [%{file: file, line: ^line, severity: :error}]}
             ] =
               Lynx.verify(binary, [%{name: {:falsehood, []}, ensures: :falsehood, proof: proof}],
                 cache: false
               )

      assert file == __ENV__.file
    end

    test "rejects invalid laws" do
      {:module, _module, binary, _} =
        defmodule Invalid do
          @compile :debug_info
          def truth(_), do: true
        end

      for {laws, message} <- [
            {[], "no laws given for LynxTest.Invalid"},
            {[:truth], "law must be a map with :name as {name, params}, got: :truth"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth}],
             "law law requires a :proof, as a binary or Lynx.Lean value"},
            {[%{name: {:law, [Lynx.var(:x)]}, proof: "rfl"}],
             "law law requires an :ensures, :reaches, or :always function name"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth, reaches: :truth, proof: "rfl"}],
             "law law accepts only one of :ensures, :reaches, and :always"},
            {[%{name: {:law, [Lynx.var(:x), Lynx.var(:x)]}, ensures: :truth, proof: "rfl"}],
             "law parameters must be variables with unique names, got: " <>
               "[%Lynx.Var{name: :x}, %Lynx.Var{name: :x}]"},
            {[%{name: {:law, [:x]}, ensures: :truth, proof: "rfl"}],
             "law parameters must be variables with unique names, got: [:x]"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth, proof: "rfl", expects: :truth}],
             ~r/unknown law key :expects/},
            {[
               %{name: {:law, [Lynx.var(:x)]}, ensures: :truth, proof: "rfl"},
               %{name: {:law, [Lynx.var(:y)]}, ensures: :truth, proof: "rfl"}
             ], "law law/1 is given more than once"}
          ] do
        assert_raise ArgumentError, message, fn -> Lynx.verify(binary, laws) end
      end

      assert_raise CompileError, ~r"undefined function LynxTest.Invalid.missing/1", fn ->
        Lynx.verify(binary, [%{name: {:law, [Lynx.var(:x)]}, ensures: :missing, proof: "rfl"}])
      end
    end

    test "verifies laws calling :erlang.atom_to_list/1 and :erlang.list_to_bitstring/1" do
      {:module, _module, binary, _} =
        defmodule ConversionBifs do
          @compile :debug_info

          def atom_to_list_literal, do: :erlang.atom_to_list(:hi) == ~c"hi"
          def empty_list_to_bitstring, do: :erlang.list_to_bitstring([]) == <<>>

          def byte_list_to_bitstring,
            do: :erlang.list_to_bitstring([1]) == <<1>>
        end

      laws = [
        %{name: {:atom_literal, []}, ensures: :atom_to_list_literal, proof: "rfl"},
        %{
          name: {:empty_bitstring, []},
          ensures: :empty_list_to_bitstring,
          proof: ~LEAN"simp [«empty_list_to_bitstring/0», Erlang.erlang.list_to_bitstring_nil]"
        },
        %{
          name: {:byte_bitstring, []},
          ensures: :byte_list_to_bitstring,
          proof: ~LEAN"""
          simp only [«byte_list_to_bitstring/0»]
          rw [Erlang.erlang.list_to_bitstring_byte_cons 1 .nil ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _) (by omega) (by omega) Erlang.erlang.list_to_bitstring_nil]
          rfl
          """
        }
      ]

      assert [%{status: :ok, diagnostics: []}, %{status: :ok, diagnostics: []}] =
               Lynx.verify(binary, laws, cache: false)
    end

    test "verifies laws calling :binary.copy/1,2" do
      {:module, _module, binary, _} =
        defmodule BinaryCopyBifs do
          @compile :debug_info

          def copy_one_requires(bin), do: is_binary(bin)
          def copy_one_ensures(bin), do: :binary.copy(bin) === bin

          def copy_two_literal,
            do: :binary.copy("ab", 3) === "ababab" and :binary.copy("ab", 0) === ""

          def copy_one_vs_two_ensures(bin), do: :binary.copy(bin, 1) === :binary.copy(bin)
        end

      laws = [
        %{
          name: {:copy_one_identity, [Lynx.var(:bin)]},
          requires: :copy_one_requires,
          ensures: :copy_one_ensures,
          proof: ~LEAN"""
          cases bin with
          | bitstring bytes lastBits valid =>
            rcases lastBits with ⟨_ | k, hk⟩
            · simp [«copy_one_ensures/1», Erlang.binary.«copy/1»]
            · simp [«copy_one_requires/1», Erlang.erlang.«is_binary/1»] at requires
          | _ => simp [«copy_one_requires/1», Erlang.erlang.«is_binary/1»] at requires
          """
        },
        %{name: {:copy_two_literal_law, []}, ensures: :copy_two_literal, proof: "rfl"},
        %{
          name: {:copy_one_vs_two, [Lynx.var(:bin)]},
          requires: :copy_one_requires,
          ensures: :copy_one_vs_two_ensures,
          proof: ~LEAN"""
          cases bin with
          | bitstring bytes lastBits valid =>
            rcases lastBits with ⟨_ | k, hk⟩
            · simp [«copy_one_vs_two_ensures/1», Erlang.binary.«copy/1»,
                Erlang.binary.copy_two_one]
            · simp [«copy_one_requires/1», Erlang.erlang.«is_binary/1»] at requires
          | _ => simp [«copy_one_requires/1», Erlang.erlang.«is_binary/1»] at requires
          """
        }
      ]

      assert [
               %{module: "Elixir.LynxTest.BinaryCopyBifs", status: :ok, diagnostics: []},
               %{module: "Elixir.LynxTest.BinaryCopyBifs._laws", status: :ok, diagnostics: []}
             ] = Lynx.verify(binary, laws, cache: false)
    end

    test "verifies laws calling :erlang.list_to_integer/1, :erlang.list_to_tuple/1, :erlang.iolist_size/1, and :erlang.integer_to_binary/2" do
      {:module, _module, binary, _} =
        defmodule MoreConversionBifs do
          @compile :debug_info

          def list_to_integer_digit_requires(d) when is_integer(d), do: d >= ?0 and d <= ?9
          def list_to_integer_digit_requires(_), do: false

          def list_to_integer_digit_ensures(d), do: :erlang.list_to_integer([d]) == d - ?0

          def list_to_tuple_roundtrip(t) when is_tuple(t),
            do: :erlang.list_to_tuple(:erlang.tuple_to_list(t)) === t

          def list_to_tuple_roundtrip(_), do: true

          def iolist_size_matches_binary(x) when is_binary(x),
            do: :erlang.iolist_size(x) == byte_size(:erlang.iolist_to_binary(x))

          def iolist_size_matches_binary(_), do: true

          def integer_to_binary_base16(neg) when is_boolean(neg),
            do:
              :erlang.integer_to_binary(if(neg, do: -255, else: 255), 16) ===
                if(neg, do: "-FF", else: "FF")

          def integer_to_binary_base16(_), do: true

          def integer_to_binary_base10_matches(n) when is_integer(n),
            do: :erlang.integer_to_binary(n, 10) === :erlang.integer_to_binary(n)

          def integer_to_binary_base10_matches(_), do: true
        end

      laws = [
        %{
          name: {:list_to_integer_digit_law, [Lynx.var(:d)]},
          requires: :list_to_integer_digit_requires,
          ensures: :list_to_integer_digit_ensures,
          proof: ~LEAN"""
          cases d with
          | integer v =>
            simp only [«list_to_integer_digit_requires/1»] at requires
            by_cases h48 : 48 ≤ v
            · by_cases h57 : v ≤ 57
              · have hlist :
                    ([UInt8.ofNat v.toNat].map fun b => Lynx.Term.integer b.toNat) =
                      [Lynx.Term.integer v] := by
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, Lynx.Term.integer.injEq,
                    and_true]
                  have hlt : v.toNat < 256 := by omega
                  simp [Nat.mod_eq_of_lt hlt]
                  omega
                have hd := Erlang.erlang.list_to_integer_decimal [UInt8.ofNat v.toNat] false
                  (by simp) (by
                    intro b hb
                    simp only [List.mem_singleton] at hb
                    subst hb
                    have hlt : v.toNat < 256 := by omega
                    constructor <;> apply UInt8.le_iff_toNat_le.mpr <;>
                      simp [Nat.mod_eq_of_lt hlt] <;> omega)
                simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hlist,
                  List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hd
                have hlt : v.toNat < 256 := by omega
                simp [«list_to_integer_digit_ensures/1», hd, Nat.mod_eq_of_lt hlt]
                omega
              · simp [h48, h57] at requires
            · simp [h48] at requires
          | _ => simp [«list_to_integer_digit_requires/1»] at requires
          """
        },
        %{
          name: {:list_to_tuple_roundtrip_law, [Lynx.var(:t)]},
          ensures: :list_to_tuple_roundtrip,
          proof: ~LEAN"""
          cases t with
          | tuple elems =>
            simp [«list_to_tuple_roundtrip/1», Erlang.erlang.«tuple_to_list/1»,
              Erlang.erlang.«list_to_tuple/1»]
          | _ => simp [«list_to_tuple_roundtrip/1»]
          """
        },
        %{
          name: {:iolist_size_matches_binary_law, [Lynx.var(:x)]},
          ensures: :iolist_size_matches_binary,
          proof: ~LEAN"""
          cases x with
          | bitstring bs last valid =>
            rcases last with ⟨_ | k, hk⟩
            · simp [«iolist_size_matches_binary/1»,
                Erlang.erlang.iolist_size_eq_byte_size_iolist_to_binary,
                Erlang.erlang.iolist_to_binary_binary, Erlang.erlang.«byte_size/1»]
            · simp [«iolist_size_matches_binary/1»]
          | _ => simp [«iolist_size_matches_binary/1»]
          """
        },
        %{
          name: {:integer_to_binary_base16_law, [Lynx.var(:neg)]},
          ensures: :integer_to_binary_base16,
          proof: ~LEAN"""
          have h1 := Erlang.erlang.integer_to_binary_2_small 15 (base := 16)
            (by decide) (by decide) (by decide)
          have h2 := Erlang.erlang.integer_to_binary_2_step 255 (base := 16)
            (by decide) (by decide) (by decide) _ h1
          have h3 := Erlang.erlang.integer_to_binary_2_neg (-255) (base := 16)
            (by decide) (by decide) (by decide) _ (by simpa using h2)
          by_cases ht : neg = .atom "true"
          · subst ht
            simp [«integer_to_binary_base16/1», h3]
            rfl
          · by_cases hf : neg = .atom "false"
            · subst hf
              have h2' : Erlang.erlang.«integer_to_binary/2» (.integer 255) (.integer 16) =
                  .ok (.bitstring (⟨#[UInt8.ofNat 70]⟩ ++ ⟨#[UInt8.ofNat 70]⟩) 0
                    (Lynx.Term.Bitstring.valid_aligned _)) := by
                simpa using h2
              simp [«integer_to_binary_base16/1», h2']
              rfl
            · cases neg <;> simp [«integer_to_binary_base16/1», Erlang.erlang.«is_boolean/1»] at * <;> contradiction
          """
        },
        %{
          name: {:integer_to_binary_base10_matches_law, [Lynx.var(:n)]},
          ensures: :integer_to_binary_base10_matches,
          proof: ~LEAN"""
          cases n with
          | integer v =>
            simp [«integer_to_binary_base10_matches/1»,
              Erlang.erlang.integer_to_binary_2_base10,
              Erlang.erlang.«integer_to_binary/1»]
          | _ => simp [«integer_to_binary_base10_matches/1»]
          """
        }
      ]

      assert [%{status: :ok, diagnostics: []}, %{status: :ok, diagnostics: []}] =
               Lynx.verify(binary, laws, cache: false)
    end

    @tag :tmp_dir
    test "verifies large literal integer matches with guarded partial_fixpoint recursion under default heartbeats",
         %{tmp_dir: tmp_dir} do
      [{module, binary}] =
        Code.compile_string("""
        defmodule LynxTest.LargeLiteralMatch do
          @compile :debug_info

          for n <- 0..69 do
            def step(unquote(n)), do: unquote(n * 2)
          end

          def step(n) when is_integer(n) and n > 69, do: step(n - 1) + 2
          def step(_), do: :error

          for n <- 0..19 do
            def flat(unquote(n)), do: unquote(n + 10)
          end

          def early_hit, do: step(3) == 6
          def late_hit, do: step(65) == 130
          def recursive_hit, do: step(72) == 144
          def rejected_hit, do: step(-1) == :error
          def flat_hits, do: flat(1) == 11 and flat(19) == 29
        end
        """)

      laws = [
        %{
          name: {:early_hit_law, []},
          ensures: :early_hit,
          proof: ~LEAN"""
          simp only [«early_hit/0»]
          rw [«step/1».eq_def]
          rfl
          """
        },
        %{
          name: {:late_hit_law, []},
          ensures: :late_hit,
          proof: ~LEAN"""
          simp only [«late_hit/0»]
          rw [«step/1».eq_def]
          rfl
          """
        },
        %{
          name: {:recursive_hit_law, []},
          ensures: :recursive_hit,
          proof: ~LEAN"""
          have h69 : «step/1» (.integer 69) = .ok (.integer 138) := by
            rw [«step/1».eq_def]; rfl
          have h70 : «step/1» (.integer 70) = .ok (.integer 140) := by
            rw [«step/1».eq_def]; simp [h69]; rfl
          have h71 : «step/1» (.integer 71) = .ok (.integer 142) := by
            rw [«step/1».eq_def]; simp [h70]; rfl
          have h72 : «step/1» (.integer 72) = .ok (.integer 144) := by
            rw [«step/1».eq_def]; simp [h71]; rfl
          simp [«recursive_hit/0», h72]
          """
        },
        %{
          name: {:rejected_hit_law, []},
          ensures: :rejected_hit,
          proof: ~LEAN"""
          simp only [«rejected_hit/0»]
          rw [«step/1».eq_def]
          rfl
          """
        },
        %{
          name: {:flat_hits_law, []},
          ensures: :flat_hits,
          proof: "rfl"
        }
      ]

      suffix = ~LEAN"partial_fixpoint"

      assert [
               %{status: :ok, diagnostics: []},
               %{status: :ok, diagnostics: []}
             ] =
               Lynx.verify(binary, laws,
                 termination_suffixes: %{{module, :step, 1} => suffix},
                 debug_dir: tmp_dir,
                 debug: :lean,
                 cache: false
               )

      source =
        File.read!(Path.join([tmp_dir | String.split(Atom.to_string(module), ".")]) <> ".lean")

      assert source =~ "partial_fixpoint"
      assert source =~ "| _0 =>\n"
    end

    @tag :tmp_dir
    test "verifies recursive sequential functions using Process.get/put with partial_fixpoint",
         %{tmp_dir: tmp_dir} do
      {:module, module, binary, _} =
        defmodule SequentialPartialFixpoint do
          @compile :debug_info

          def tally(n) when is_integer(n) and n > 0 do
            cur = Process.get(:acc, 0)
            Process.put(:acc, cur + 1)
            tally(n - 1)
          end

          def tally(_n), do: Process.get(:acc, 0)

          def tally_requires(n), do: is_integer(n) and n >= 0
          def tally_ensures(n), do: tally(n) == n
        end

      laws = [
        %{
          name: {:tally_law, [Lynx.var(:n)]},
          requires: :tally_requires,
          ensures: :tally_ensures,
          proof: ~LEAN"""
          open Lynx in
          cases n with
          | integer v =>
            have hv : 0 ≤ v := by
              simp [«tally_requires/1», Erlang.erlang.«is_integer/1»,
                Erlang.erlang.«>=/2», Lynx.Except.andAlso] at requires
              by_cases h0 : 0 ≤ v
              · exact h0
              · have hlt : compare v 0 = .lt := Int.compare_eq_lt.mpr (by omega)
                simp [hlt] at requires
            obtain ⟨k, rfl⟩ : ∃ k : Nat, v = k := ⟨v.toNat, by omega⟩
            have inv : ∀ (d : Dispatcher) (k : Nat) (acc : Int) (env : Environment),
                (Erlang.erlang.«get/1» d (.atom "acc") env = .ok (.atom "undefined") env ∧ acc = 0 ∨
                 Erlang.erlang.«get/1» d (.atom "acc") env = .ok (.integer acc) env) →
                ∃ env', «tally/1» d (.integer k) env = .ok (.integer (acc + k)) env' := by
              intro d k
              induction k with
              | zero =>
                intro acc env hget
                rw [«tally/1».eq_def]
                rcases hget with ⟨hundef, rfl⟩ | hint
                · refine ⟨env, ?_⟩
                  simp [Sequential.guard, Sequential.tryWith, Sequential.andAlso,
                    Bind.bind, Sequential.bind, Erlang.erlang.«is_integer/1»,
                    Elixir.Process.«get/2», hundef]
                · refine ⟨env, ?_⟩
                  simp [Sequential.guard, Sequential.tryWith, Sequential.andAlso,
                    Bind.bind, Sequential.bind, Erlang.erlang.«is_integer/1»,
                    Elixir.Process.«get/2», hint]
              | succ k ih =>
                intro acc env hget
                rw [«tally/1».eq_def]
                have hgt : Erlang.erlang.«>/2» (.integer ((k + 1 : Nat) : Int)) (.integer 0) =
                    .ok (.atom "true") := by
                  have hlt : (0 : Int) < (k : Int) + 1 := by omega
                  simp [Erlang.erlang.«>/2», Int.compare_eq_gt.mpr hlt]
                have hput_seq : ∀ (v : Term) (next : Term → Sequential Term) (env0 : Environment),
                    (Elixir.Process.«put/2» d (.atom "acc") v >>= next) env0 =
                      next (match (List.findSome? (fun x =>
                        if Term.equalExact (Term.fuel (.atom "acc") x.fst) (.atom "acc") x.fst
                        then some x.snd else none) env0.pdict).getD (.atom "undefined") with
                        | .atom "undefined" => .atom "nil"
                        | other => other)
                        ⟨env0.currentPid, env0.refCounter,
                          (.atom "acc", v) :: env0.pdict.filter (fun e =>
                            !Term.equalExact (Term.fuel (.atom "acc") e.1) (.atom "acc") e.1),
                          env0.recorded⟩ := by
                  intro v next env0
                  simp [Elixir.Process.«put/2», Erlang.erlang.«put/2», Bind.bind,
                    Sequential.bind, Sequential.get, Sequential.set, Pure.pure, Sequential.ok]
                  cases (List.findSome? (fun x =>
                    if Term.compareExact ((Term.atom "acc").fuel x.fst) (Term.atom "acc") x.fst = .eq
                    then some x.snd else none) env0.pdict).getD (.atom "undefined") <;>
                    try rfl
                  rename_i s
                  by_cases hs : s = "undefined" <;> simp [hs]
                let env1 : Environment :=
                  ⟨env.currentPid, env.refCounter, (.atom "acc", .integer (acc + 1)) ::
                    env.pdict.filter (fun e => !Term.equalExact (Term.fuel (.atom "acc") e.1) (.atom "acc") e.1),
                    env.recorded⟩
                have hget1 : Erlang.erlang.«get/1» d (.atom "acc") env1 = .ok (.integer (acc + 1)) env1 := rfl
                obtain ⟨env', ihCall⟩ := ih (acc + 1) env1 (.inr hget1)
                refine ⟨env', ?_⟩
                rcases hget with ⟨hundef, rfl⟩ | hint
                · simp only [Sequential.guard, Sequential.tryWith, Sequential.andAlso,
                    Bind.bind, Sequential.bind, Sequential.ofExcept,
                    Erlang.erlang.«is_integer/1», hgt, Term.true, Elixir.Process.«get/2»]
                  rw [hundef]
                  simp only [Pure.pure, Sequential.ok, Erlang.erlang.«+/2», Erlang.erlang.«-/2»]
                  have hstep : (Elixir.Process.«put/2» d (.atom "acc") (.integer (0 + 1)) >>= fun _ =>
                      «tally/1» d (.integer (((k : Int) + 1) - 1))) env =
                      «tally/1» d (.integer (k : Int)) env1 := by
                    simpa [env1, show ((k : Int) + 1) - 1 = (k : Int) by omega] using
                      hput_seq (.integer (0 + 1)) (fun _ => «tally/1» d (.integer (k : Int))) env
                  change (Elixir.Process.«put/2» d (.atom "acc") (.integer (0 + 1)) >>= fun _ =>
                      «tally/1» d (.integer (((k : Int) + 1) - 1))) env = _
                  rw [hstep]
                  simpa [show ((k : Int) + 1) = 0 + 1 + (k : Int) by omega] using ihCall
                · simp only [Sequential.guard, Sequential.tryWith, Sequential.andAlso,
                    Bind.bind, Sequential.bind, Sequential.ofExcept,
                    Erlang.erlang.«is_integer/1», hgt, Term.true, Elixir.Process.«get/2»]
                  rw [hint]
                  simp only [Pure.pure, Sequential.ok, Erlang.erlang.«+/2», Erlang.erlang.«-/2»]
                  have hstep : (Elixir.Process.«put/2» d (.atom "acc") (.integer (acc + 1)) >>= fun _ =>
                      «tally/1» d (.integer (((k : Int) + 1) - 1))) env =
                      «tally/1» d (.integer (k : Int)) env1 := by
                    simpa [env1, show ((k : Int) + 1) - 1 = (k : Int) by omega] using
                      hput_seq (.integer (acc + 1)) (fun _ => «tally/1» d (.integer (k : Int))) env
                  change (Elixir.Process.«put/2» d (.atom "acc") (.integer (acc + 1)) >>= fun _ =>
                      «tally/1» d (.integer (((k : Int) + 1) - 1))) env = _
                  rw [hstep]
                  simpa [show acc + ((k : Int) + 1) = acc + 1 + (k : Int) by omega] using ihCall
            refine ⟨0, fun depth _ => ?_⟩
            have h0 : Erlang.erlang.«get/1» (Dispatcher.ofTable [] depth) (.atom "acc") {} =
                .ok (.atom "undefined") {} := rfl
            obtain ⟨env', htally⟩ := inv (Dispatcher.ofTable [] depth) k 0 {} (.inl ⟨h0, rfl⟩)
            simp [«tally_ensures/1», Lynx.apply_eq, Bind.bind, Sequential.bind, htally,
              Sequential.ok, Erlang.erlang.«==/2»]
          | _ =>
            simp [«tally_requires/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso] at requires
          """
        }
      ]

      suffix = ~LEAN"partial_fixpoint"

      assert [
               %{module: "Elixir.Process", status: :ok, diagnostics: []},
               %{
                 module: "Elixir.LynxTest.SequentialPartialFixpoint",
                 status: :ok,
                 diagnostics: []
               },
               %{
                 module: "Elixir.LynxTest.SequentialPartialFixpoint._laws",
                 status: :ok,
                 diagnostics: []
               }
             ] =
               Lynx.verify(binary, laws,
                 termination_suffixes: %{{module, :tally, 1} => suffix},
                 debug_dir: tmp_dir,
                 debug: :lean,
                 cache: false
               )

      source =
        File.read!(Path.join([tmp_dir | String.split(Atom.to_string(module), ".")]) <> ".lean")

      assert source =~ "Lynx.Sequential Lynx.Term"
      assert source =~ "partial_fixpoint"
    end
  end

  describe "~LEAN" do
    test "preserves inline positions" do
      line = __ENV__.line + 1
      proof = ~LEAN"rfl"

      assert %Lynx.Lean{source: "rfl", indentation: 0, span: {^line, 21}, file: file} = proof
      assert file == __ENV__.file
    end

    test "preserves heredoc positions and indentation" do
      line = __ENV__.line + 3

      proof = ~LEAN"""
      rfl
      """

      assert %Lynx.Lean{source: "rfl\n", indentation: 6, span: {^line, 7}} = proof
    end
  end
end
