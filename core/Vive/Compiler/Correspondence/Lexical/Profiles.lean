-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scalar
import Vive.Compiler.Correspondence.Regions.Invocation
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! A lexical call passes its input words in order and receives its
    result in the trailing slot. A caller uses an imported name,
    arity and result domain. Agreement relates each permitted response
    to an actual prepared call or a hypothesized recursive contract. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference

def callArgs (args : List UInt64) : Slots :=
  (args.map (fun x => some (Value.word x)) ++ [none]).toArray

abbrev start (q : CheckedProc) (args : List UInt64) := Machine.frame q (callArgs args)

structure Profile where
  symbol : String
  arity : Nat
  result : Domain

abbrev Imports := String → Option Profile

def isolated : Imports := fun _ => none

structure Worker where
  proc : CheckedProc
  output : Nat
  result : Domain
  imports : Imports

def produced (i : Nat) (range : Domain) (answer : Option UInt64) (slots : Slots) :=
  slots[i]? = some (answer.map Value.word) ∧ ∀ w ∈ answer, range.contains w

abbrev Responses (σ : Type) := Region.Meaning Event (World σ)

structure Agreement (imports : Imports) (p : Checked) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (calls : Contract σ) (accepts : Responses σ) : Prop where
  runs : entails calls (actual p policy oracle)
  produce : ∀ {name sig args a value b}, imports name = some sig → args.length = sig.arity →
    accepts ⟨name,args,value⟩ a b → ∃ slots,
      Invoked p oracle calls sig.symbol (callArgs args) a (.returned value.isSome slots) b ∧
      produced sig.arity sig.result value slots
  observe : ∀ {name sig args a stop b}, imports name = some sig → args.length = sig.arity →
    Invoked p oracle calls sig.symbol (callArgs args) a stop b → ∃ value slots,
      accepts ⟨name,args,value⟩ a b ∧ stop = .returned value.isSome slots ∧
      produced sig.arity sig.result value slots

theorem Agreement.isolated : Agreement Lexical.isolated p policy oracle (actual p policy oracle) accepts where
  runs := fun r => r
  produce := fun h => by cases h
  observe := fun h => by cases h

end Vive.Compiler.Correspondence.Lexical
