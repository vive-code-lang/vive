-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Library
import Vive.Frontend.Inputs
import Vive.Surface.Package.Interface
import ViveProofs.CoreSyntax.Import.Group
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-! A plain dependency reaching the Core frontend denotes a protocol
    library or a relative file path. File discovery also records the
    qualifier of a named imported module. -/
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

inductive Line : List String → Prop where
  | lib (library : Library) : Line ["import",library.name]
  | named (valid : Named n) : Line ["import",n]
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

theorem bare_iff : (Line ["import",n] ∧ (Path n → Relative n)) ↔
    Named n ∨ ∃ item, importItem loc n = .ok item := by
  constructor
  · rintro ⟨h,relative⟩
    cases h with
    | named ok => exact .inl ok
    | lib l => exact .inr ⟨_,item_iff.mpr (.inl ⟨l,rfl,rfl⟩)⟩
    | file p => exact .inr ⟨_,item_iff.mpr (.inr ⟨relative p,rfl⟩)⟩
  · rintro (ok | ⟨_,read⟩)
    · exact ⟨.named ok,fun p => (ok.1 p).elim⟩
    rcases item_iff.mp read with ⟨l,rfl,_⟩ | ⟨p,_⟩
    · exact ⟨.lib l,fun h => (library l h).elim⟩
    · exact ⟨.file p.1,fun _ => p⟩

/-- The name accepted by both binders is precisely the qualifier in the
    physical import grammar. -/
theorem qualifier_iff : Vive.Source.qualifierError? a = none ↔ Name a := by
  simp [Vive.Source.qualifierError?,Name,Grammar.Lexical.name_iff]

/-- The package binder accepts a grammatical qualifier only when
    earlier uses select the same import. -/
theorem bind_iff {prior next : Std.HashMap String String} :
    Vive.Surface.Package.bindImport path site prior alias target = .ok next ↔
    Name alias ∧ (prior[alias]? = none ∨ prior[alias]? = some target) ∧
    prior.insert alias target = next := by
  rw [← qualifier_iff]
  unfold Vive.Surface.Package.bindImport
  cases Vive.Source.qualifierError? alias with
  | some err => simp [Vive.Surface.failAt,bind,Except.bind]
  | none =>
    cases old : prior[alias]? with
    | none => simp [old,pure,Except.pure,bind,Except.bind]
    | some name =>
      by_cases same : name = target <;> simp [old,same,Vive.Surface.failAt,pure,Except.pure,bind,Except.bind]

/-- Every preceding lookup survives a successful bind. -/
theorem bound_lookup {prior next : Std.HashMap String String}
    (h : Vive.Surface.Package.bindImport path site prior alias target = .ok next) :
    next[key]? = some value ↔ prior[key]? = some value ∨ (key = alias ∧ target = value) := by
  obtain ⟨_,valid,rfl⟩ := bind_iff.mp h
  by_cases same : key = alias
  · subst key
    rcases valid with old | old <;> simp [old,Std.HashMap.getElem?_insert]
  · simp [Std.HashMap.getElem?_insert,same,Ne.symm same]

def Target (d : FileImport) :=
  match d.alias with
  | none => Path d.name
  | some a => (Path d.name ∨ Dotted d.name) ∧ Name a

theorem listed_iff (read : FileImport.parse? n ws = some d) : Line ws ↔ Target d := by
  cases (form_iff n).mp read with
  | named ok => exact ⟨fun _ => ⟨.inr ok.2.2,ok.2.2.last⟩,fun _ => .named ok⟩
  | direct p =>
    constructor
    · intro h; cases h with
      | lib l => exact (library l p).elim
      | named ok => exact (ok.1 p).elim
      | file ok => exact ok
    · exact .file
  | aliased =>
    constructor
    · intro h; cases h with | qualified t n => exact ⟨t,n⟩
    · exact fun h => .qualified h.1 h.2

end ViveProofs.CoreSyntax.Import
