-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Effect
import ViveProofs.CoreSyntax.Header.Names

/-! Source syntax of a provider effect. Its operand and optional flag
    names are inherited from the physical argument declarations. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Slot)
open Text (Delimited)
open Header (Name)

inductive Targets (text : String) : Prop
  | single (src : Delimited ':' text.toList [name]) (id : Name name)
  | pair (src : Delimited ':' text.toList [name,mode]) (id : Name name) (flag : Name mode)

def Syntax (text : String) := text = "pure" ∨ ∃ label body, Subject text label body ∧ Targets body

def Named (args : List Slot) := ∀ s ∈ args, Name s.name

private theorem named (ns : Named args) (a : First n args i s) : Name n := by
  obtain ⟨idx,id⟩ := a.atIndex
  exact id ▸ ns s (List.mem_of_getElem? idx)

theorem Contract.syntax (c : Contract p nowait text out) (args : Named p.args) : Syntax text := by
  cases c with
  | pure => exact .inl rfl
  | effect src _ _ places _ _ =>
    refine .inr ⟨_,_,src,?_⟩
    cases places with
    | single words a => exact .single words (named args a)
    | pair words a b => exact .pair words (named args a) (named args b)

def targets (s : String) :=
  match s.splitOn ":" with
  | [x] => Vive.Identifier.valid x true
  | [x,y] => Vive.Identifier.valid x true && Vive.Identifier.valid y true
  | _ => false

theorem targets_iff (s : String) : targets s ↔ Targets s := by
  have parts (xs) : s.splitOn ":" = xs ↔ Delimited ':' s.toList xs := Text.splitOn_iff s ':'
  constructor
  · intro h
    unfold targets at h
    split at h
    · rename_i x eq
      exact .single ((parts _).mp eq) ((Grammar.Lexical.name_iff _ _).mp h)
    · rename_i x y eq
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact .pair ((parts _).mp eq) ((Grammar.Lexical.name_iff _ _).mp a) ((Grammar.Lexical.name_iff _ _).mp b)
    · contradiction
  · intro h
    cases h with
    | single parts_ n => simp [targets,(parts _).mpr parts_,(Grammar.Lexical.name_iff _ _).mpr n]
    | pair parts_ n m =>
      simp [targets,(parts _).mpr parts_,(Grammar.Lexical.name_iff _ _).mpr n,(Grammar.Lexical.name_iff _ _).mpr m]

def spelling (spec : String) :=
  spec == "pure" || match Vive.Frontend.Provider.withSubject spec with
    | .ok (_,subject) => targets subject
    | .error _ => false

theorem spelling_iff (s : String) : spelling s ↔ Syntax s := by
  unfold spelling Syntax
  cases e : Vive.Frontend.Provider.withSubject s with
  | error _ => simp [←subject_iff,e]
  | ok p => cases p; simp [←subject_iff,e,targets_iff,and_assoc]

end ViveProofs.CoreSyntax.Physical.Provider
