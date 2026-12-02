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

    test "verifies laws calling :erlang.list_to_tuple/1 and :erlang.iolist_size/1" do
      {:module, _module, binary, _} =
        defmodule MoreConversionBifs do
          @compile :debug_info

          def list_to_tuple_roundtrip(t) when is_tuple(t),
            do: :erlang.list_to_tuple(:erlang.tuple_to_list(t)) === t

          def list_to_tuple_roundtrip(_), do: true

          def iolist_size_matches_binary(x) when is_binary(x),
            do: :erlang.iolist_size(x) == byte_size(:erlang.iolist_to_binary(x))

          def iolist_size_matches_binary(_), do: true
        end

      laws = [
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
        }
      ]

      assert [%{status: :ok, diagnostics: []}, %{status: :ok, diagnostics: []}] =
               Lynx.verify(binary, laws, cache: false)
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
