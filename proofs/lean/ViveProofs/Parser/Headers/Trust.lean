-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Provider
import ViveProofs.Grammar.Identifier

/-! A provider modifier is operative when followed by an identifier.
    Every supported C contract includes the nounwind obligation. -/
namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (providerMode)
open Grammar.Lexical (Name name_iff)

def named (ts : Array Token) (i : Nat) := ∃ t, ts[i]? = some t ∧ Name t.text false

theorem named_iff : ts[i]?.any (fun (t : Token) => Vive.Identifier.valid t.text) ↔ named ts i := by
  unfold named
  cases ts[i]? <;> simp [name_iff]

def mark (ts : Array Token) (m : String) := ts[2]!.text = m ∧ named ts 3

def escapes (ts : Array Token) := ts[3]!.text = "noescape" ∧ named ts 4

def Trust (ts : Array Token) (out : Nat × List String) :=
  (mark ts "noescape" ∧ (3,["nounwind","noescape"]) = out) ∨
  (mark ts "threadsafe" ∧ escapes ts ∧ (4,["threadsafe","nounwind","noescape"]) = out) ∨
  (mark ts "threadsafe" ∧ ¬escapes ts ∧ (3,["threadsafe","nounwind"]) = out) ∨
  (mark ts "transfer" ∧ (3,["transfer","nounwind"]) = out) ∨
  (¬mark ts "noescape" ∧ ¬mark ts "threadsafe" ∧ ¬mark ts "transfer" ∧ (2,["nounwind"]) = out)

theorem trust_iff : providerMode ts = out ↔ Trust ts out := by
  unfold providerMode Trust mark escapes
  simp only [←named_iff]
  by_cases yes : ts[3]?.any (fun t => Vive.Identifier.valid t.text)
  · simp only [yes,↓reduceIte,and_true]
    by_cases first : ts[2]!.text = "noescape"
    · simp [first]
    by_cases second : ts[2]!.text = "threadsafe"
    · by_cases third : ts[3]!.text = "noescape" ∧ ts[4]?.any (fun t => Vive.Identifier.valid t.text) <;> simp [second,third]
    by_cases last : ts[2]!.text = "transfer" <;> simp [first,second,last]
  · simp [yes]

theorem Trust.nounwind (h : Trust ts out) : "nounwind" ∈ out.2 := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> simp

end ViveProofs.Parser.Headers.External
