-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Layouts.Declaration
import ViveProofs.CoreSyntax.Types.Expression

/-! Three inventory components collect a single physical header for
    each declaration with the designated first word. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Line)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (Item classify importItem)
open Header (bind_iff)

inductive RowKind where
  | alias | fields | binding

namespace RowKind

def Accepts : RowKind → Option String → Prop
  | .alias, w => w = some "type" ∨ w = some "domain"
  | .fields,w => w = some "bytefields"
  | .binding,w => w = some "bind"

instance : Decidable (Accepts k w) := by cases k <;> unfold Accepts <;> infer_instance

abbrev Header : RowKind → Type
  | .alias | .fields => Line
  | .binding => Vive.Frontend.BindingHeader

def located (k : RowKind) (path : String) (d : Declaration) : k.Header :=
  match k with
  | .alias | .fields => locatedLine path d.header
  | .binding => Vive.Frontend.locatedBinding path d

def item : (k : RowKind) → k.Header → Item
  | .alias => .alias | .fields => .byteFields | .binding => .binding

def stored (k : RowKind) (file : Inputs) : List k.Header :=
  match k with
  | .alias => file.aliases.toList | .fields => file.byteFields.toList | .binding => file.bindings.toList

private def extract : (k : RowKind) → Item → Option k.Header
  | .alias,.alias ln | .fields,.byteFields ln => some ln
  | .binding,.binding ln => some ln
  | _,_ => none

private def projection (k : RowKind) : Projection k.Header where
  view := k.stored
  item := k.extract
  empty_ _ _ _ := by cases k <;> rfl
  append_ d started i := by cases k <;> cases i <;> simp [Inputs.append,stored,extract]

def original (k : RowKind) (path : String) (d : Declaration) : Option k.Header :=
  if k.Accepts d.header.words.head? then some (k.located path d) else none

def lines (k : RowKind) (m : Module) := m.declarations.toList.filterMap (k.original (m.file.getD ""))

private theorem other (k : RowKind) {ln : k.Header} (h : importItem loc dep = .ok (k.item ln)) : False := by
  unfold importItem at h
  cases e : Vive.Std.Library.resolve dep <;> simp only [e,pure_bind] at h
  · split at h <;> cases k <;> cases h
  · cases k <;> cases h

private theorem classify_row {d : Declaration} (k : RowKind) (tag : k.Accepts d.header.words.head?) :
    classify path d = .ok (k.item (k.located path d)) := by
  have words : (locatedLine path d.header).words = d.header.words := rfl
  cases k <;> simp only [Accepts] at tag
  case' alias => rcases tag with tag | tag
  all_goals
    obtain ⟨_,hdr⟩ := List.head?_eq_some_iff.mp tag
    simp [classify,Declaration.words,Inputs.nominalHead,hdr,words,item,located,pure,Except.pure,bind,Except.bind]

theorem classify_iff (k : RowKind) {ln : k.Header} : classify path d = .ok (k.item ln) ↔
    k.Accepts d.header.words.head? ∧ k.located path d = ln := by
  constructor
  · intro h
    unfold classify at h
    dsimp only at h
    split at h
    · repeat' split at h
      all_goals cases k <;> cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    · cases k <;> cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    all_goals first
    | exact (other k h).elim
    | obtain ⟨_,_,h⟩ := bind_iff.mp h; cases k <;> cases h
    | rename_i eq
      cases k <;> cases h
      all_goals
        have words : (locatedLine path d.header).words = d.header.words := rfl
        rw [words] at eq
        simp [Accepts,eq,located]
  · rintro ⟨tag,rfl⟩
    exact classify_row k tag

private theorem selected (k : RowKind) {ln : k.Header} : k.projection.select path d = some ln ↔ classify path d = .ok (k.item ln) := by
  unfold Projection.select
  cases classify path d with
  | error e => simp [Except.toOption]
  | ok i => cases k <;> cases i <;> simp [Except.toOption,projection,extract,item]

private theorem select (k : RowKind) (path : String) (d : Declaration) :
    k.projection.select path d = k.original path d := by
  apply Option.ext
  intro x
  simp [original,selected,classify_iff]

theorem inventory (k : RowKind) (h : parseModule m = .ok f) : k.stored f = k.lines m := by
  obtain ⟨src,rows⟩ := k.projection.inventory h
  rw [src,funext (k.select _)] at rows
  exact rows

theorem inventories (k : RowKind) {modules : List Module} {files : List Inputs} (run : modules.mapM parseModule = .ok files) :
    files.flatMap k.stored = modules.flatMap k.lines := by
  have reps := (Types.each_iff parseModule).mp run
  clear run
  induction reps with
  | nil => rfl
  | cons a _ ih => simp [k.inventory a,ih]

theorem member (k : RowKind) {line : k.Header} : line ∈ k.lines m ↔ ∃ d ∈ m.declarations.toList,
    k.Accepts d.header.words.head? ∧ k.located (m.file.getD "") d = line := by
  simp [lines,original]

private theorem original_same (k : RowKind) (h : Layouts.Matches Layouts.SameDecl ds es) :
    es.filterMap (k.original path) = ds.filterMap (k.original path) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hd _ ih =>
    have sites := congrArg Declaration.callSites hd.info
    change b.callSites = a.callSites at sites
    have eq : k.original path b = k.original path a := by
      cases k <;> simp [original,located,Vive.Frontend.locatedBinding,hd.header,sites]
    cases source : k.original path a <;> simp [source,eq,ih]

theorem same (k : RowKind) (h : Layouts.SameUnit a b) : k.lines b = k.lines a := by
  rw [lines,lines,h.file,k.original_same h.decls]

theorem retained (k : RowKind) (h : Layouts.Retains ms ns) : ns.flatMap k.lines = ms.flatMap k.lines := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [k.same hd,ih]

end RowKind
end ViveProofs.CoreSyntax.Linked
