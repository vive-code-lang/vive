-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient
import ViveProofs.Text.Split

/-! An ambient instruction carries one precision and one operation
    name separated by a single dot. -/
namespace ViveProofs.Parser.Ambient
open Vive.Core (AmbientOp)
open Vive.IEEE (Precision)

def Qualified (text : String) (p : Precision) (name : String) :=
  text = p.spelling ++ "." ++ name ∧ '.' ∉ name.toList

private theorem separator (p : Precision) : '.' ∉ p.spelling.toList := by cases p <;> decide

private theorem split_name (p : Precision) (name : String) :
    text.splitOn "." = [p.spelling,name] ↔ Qualified text p name := by
  rw [show "." = String.singleton '.' by rfl, Text.splitOn_two]
  simp only [separator,not_false_eq_true,true_and,Qualified]
  constructor
  · rintro ⟨eq,valid⟩
    refine ⟨String.ext ?_,valid⟩
    change text.toList = (p.spelling.toList ++ ['.']) ++ name.toList
    simpa using eq
  · rintro ⟨rfl,valid⟩
    refine ⟨?_,valid⟩
    change (p.spelling.toList ++ ['.']) ++ name.toList = _
    simp

theorem qualified_iff : AmbientOp.parts? text = some (p,name) ↔ Qualified text p name := by
  rw [←split_name]
  unfold AmbientOp.parts?
  constructor
  · intro h
    split at h <;> cases h <;> assumption
  · intro h
    rw [h]
    cases p <;> rfl

theorem Qualified.unique (a : Qualified text p x) (b : Qualified text q y) : p = q ∧ x = y := by
  have eq := (qualified_iff.mpr a).symm.trans (qualified_iff.mpr b)
  simpa using eq

end ViveProofs.Parser.Ambient
