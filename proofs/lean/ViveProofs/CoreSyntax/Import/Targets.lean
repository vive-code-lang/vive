-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Library
import Vive.Frontend.Inputs
import ViveProofs.CoreSyntax.Import.Grammar

/-! The lowered import word has a protocol, physical dependency or
    procedure parameter as its target. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Std (Library)
open Vive.Source (FileImport)
open Vive.Frontend.Inputs (importItem Item)
open Header (Name)

def Relative (w : String) := Path w ∧ (System.FilePath.mk w).isRelative

theorem relative_iff : (FileImport.isPath s && (System.FilePath.mk s).isRelative) ↔ Relative s := by
  simp only [Bool.and_eq_true,FileImport.isPath,path_iff,Relative]

theorem builtin_iff : Library.resolve n = .ok l ↔ n = l.name :=
  library_resolve_iff

private theorem library (l : Library) : ¬Path l.name := by
  rintro (⟨s,eq⟩ | slash)
  · have dot : '.' ∈ l.name.toList := by rw [eq]; simp [String.toList]
    cases l <;> contradiction
  · cases l <;> contradiction

def Bare (word : String) (item : Item) :=
  (∃ lib : Library, word = lib.name ∧ item = .library lib) ∨ Relative word ∧ item = .skip

theorem item_iff : importItem loc dep = .ok item ↔ Bare dep item := by
  unfold importItem Bare
  cases e : Library.resolve dep with
  | ok lib =>
    have blocked : ¬Relative dep := fun p => library lib (builtin_iff.mp e ▸ p.1)
    simp [←builtin_iff,e,blocked,pure,Except.pure,eq_comm]
  | error msg =>
    simp only [←relative_iff,←builtin_iff,e]
    cases guard_ : (FileImport.isPath dep && (System.FilePath.mk dep).isRelative) <;>
      simp [guard_,bind,Except.bind,pure,Except.pure,throw] <;> exact eq_comm

inductive Directive : List String → Prop where
  | lib (library : Library) : Directive ["import",library.name]
  | file (path : Path n) : Directive ["import",n]
  | parameter (id_ : Name n) : Directive ["import","proc",n]
  | qualified (path : Path n) (alias : Name a) : Directive ["import",n,"as",a]

theorem bare_iff : (Directive ["import",n] ∧ (Path n → Relative n)) ↔
    ∃ item, importItem loc n = .ok item := by
  constructor
  · rintro ⟨h,relative⟩
    cases h with
    | lib l => exact ⟨_,item_iff.mpr (.inl ⟨l,rfl,rfl⟩)⟩
    | file p => exact ⟨_,item_iff.mpr (.inr ⟨relative p,rfl⟩)⟩
  · rintro ⟨_,read⟩
    rcases item_iff.mp read with ⟨l,rfl,_⟩ | ⟨p,_⟩
    · exact ⟨.lib l,fun h => (library l h).elim⟩
    · exact ⟨.file p.1,fun _ => p⟩

def Target (d : FileImport) :=
  Path d.name ∧ ∀ a, d.alias = some a → Name a

theorem listed_iff (read : FileImport.parse? n ws = some d) : Directive ws ↔ Target d := by
  cases (form_iff n).mp read with
  | direct p => exact ⟨fun _ => ⟨p,by simp⟩,fun _ => .file p⟩
  | aliased =>
    simp only [Target,Option.some.injEq,forall_eq']
    constructor
    · intro h; cases h with | qualified p a => exact ⟨p,a⟩
    · exact fun h => .qualified h.1 h.2

end ViveProofs.CoreSyntax.Import
