-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Read
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.CoreSyntax.StorageOp.Words

/-! The lexical alphabets of case names, payload names and
    labels exclude both standalone separators. A printed list
    of named arms therefore recovers the identical ordered arms. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Physical.Nominal (Sections)
open Types (Each)
namespace Variant
open Header (Name)
open CoreSyntax.StorageOp (OperandName)

def Named (a : Arm) := Name a.1 ∧ (∀ s ∈ a.2.1, OperandName s) ∧ Name a.2.2

def Declared (arms : List Arm) := ∀ a ∈ arms, Named a

private theorem no_arrow (h : OperandName s) : s ≠ "->" := by
  rintro rfl
  have no := h.excludes (c:='>') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
  contradiction

private theorem no_pipe (h : OperandName s) : s ≠ "|" := by
  rintro rfl
  have no := h.excludes (c:='|') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
  contradiction

theorem Named.pattern (h : Named a) : ∀ w ∈ Variant.pattern a, OperandName w := List.forall_mem_cons.mpr ⟨.inl h.1,h.2.1⟩

theorem Named.pipe (h : Named a) : "|" ∉ spell a := by
  simp only [spell,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rintro (before|sep|eq)
  · exact no_pipe (h.pattern _ before) rfl
  · contradiction
  · exact no_pipe (.inl h.2.2) eq.symm

theorem Named.branch (h : Named a) : Branch (spell a) a := ⟨rfl,fun m => no_arrow (h.pattern _ m) rfl⟩

private theorem each (h : Declared arms) : Each Branch (arms.map spell) arms := by
  induction arms with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨arm,others⟩ := List.forall_mem_cons.mp h
    exact .cons arm.branch (ih others)

private theorem nest (xs : List String) (clean : "|" ∉ xs) (suffix_ : Sections ws (z::zs)) :
    Sections (xs++ws) ((xs++z)::zs) := by
  induction xs with
  | nil => exact suffix_
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at clean
    exact .word (Ne.symm clean.1) (ih clean.2)

private theorem sections (h : Declared arms) (nonempty : arms ≠ []) :
    Sections (Sections.print (arms.map spell)) (arms.map spell) := by
  induction arms with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    cases xs with
    | nil => simpa [Sections.print] using nest (spell x) a.pipe .done
    | cons y ys =>
      simpa [Sections.print] using nest (spell x) a.pipe (.next (ih b (by simp)))

theorem Declared.arms (h : Declared as_) (more : as_ ≠ []) : Arms (Sections.print (as_.map spell)) as_ :=
  ⟨_,sections h more,each h⟩

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
