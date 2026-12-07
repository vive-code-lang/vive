-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Library
import Vive.Frontend.Inputs
import ViveProofs.CoreSyntax.Import.Group
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-! A plain dependency reaching the Core frontend denotes a protocol
    library or a relative .vive path. File discovery also records the
    qualifier of a named imported module. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Std (Library)
open Vive.Source (FileImport)
open Vive.Frontend.Inputs (importItem Item)
open Header (Name)

def Relative (w : String) :=
  (∃ stem, w.toList = stem ++ ".vive".toList) ∧ (System.FilePath.mk w).isRelative

theorem relative_iff : (s.endsWith ".vive" && (System.FilePath.mk s).isRelative) ↔ Relative s := by
  simp only [Bool.and_eq_true,Text.endsWith_iff,Relative]

def Dotted (w : String) := ∃ parts, Text.Delimited '.' w.toList parts ∧ ∀ n ∈ parts, Name n

theorem dotted_iff : (w.splitOn ".").all (Vive.Identifier.valid · true) ↔ Dotted w := by
  have split_ (ps) : w.splitOn "." = ps ↔ Text.Delimited '.' w.toList ps := Text.splitOn_iff w '.'
  simp only [Dotted,←split_]
  simp [Name,Grammar.Lexical.name_iff]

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
    have blocked : ¬Relative dep := fun p => library lib (.inl (builtin_iff.mp e ▸ p.1))
    simp [←builtin_iff,e,blocked,pure,Except.pure,eq_comm]
  | error msg =>
    simp only [←relative_iff,←builtin_iff,e]
    cases guard_ : (dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative) <;>
      simp [guard_,bind,Except.bind,pure,Except.pure,throw] <;> exact eq_comm

inductive Line : List String → Prop where
  | lib (library : Library) : Line ["import",library.name]
  | file (path : Path n) : Line ["import",n]
  | parameter (id_ : Name n) : Line ["import","proc",n]
  | qualified (name : Path n ∨ Dotted n) (alias : Name a) : Line ["import",n,"as",a]

def Directive (ws : List String) := Line ws ∨ ∃ line ds, Group line ws ds

theorem singular (ws) : Directive ("import" :: ws) ↔ Line ("import" :: ws) := by
  refine ⟨?_,Or.inl⟩
  rintro (line | ⟨_,_,group⟩)
  · exact line
  · generalize e : "import" :: ws = terms at group
    cases group <;> simp at e

theorem bare_iff : (Line ["import",n] ∧ (Path n → Relative n)) ↔ ∃ item, importItem loc n = .ok item := by
  constructor
  · rintro ⟨h,relative⟩
    cases h with
    | lib l => exact ⟨_,item_iff.mpr (.inl ⟨l,rfl,rfl⟩)⟩
    | file p => exact ⟨_,item_iff.mpr (.inr ⟨relative p,rfl⟩)⟩
  · rintro ⟨_,read⟩
    rcases item_iff.mp read with ⟨l,rfl,_⟩ | ⟨p,_⟩
    · exact ⟨.lib l,fun h => (library l h).elim⟩
    · exact ⟨.file (.inl p.1),fun _ => p⟩

def Target (d : FileImport) :=
  match d.alias with
  | none => Path d.name
  | some a => (Path d.name ∨ Dotted d.name) ∧ Name a

theorem listed_iff (read : FileImport.parse? n ws = some d) : Line ws ↔ Target d := by
  cases (form_iff n).mp read with
  | direct p =>
    constructor
    · intro h; cases h with
      | lib l => exact (library l p).elim
      | file ok => exact ok
    · exact .file
  | aliased =>
    constructor
    · intro h; cases h with | qualified t n => exact ⟨t,n⟩
    · exact fun h => .qualified h.1 h.2

end ViveProofs.CoreSyntax.Import
