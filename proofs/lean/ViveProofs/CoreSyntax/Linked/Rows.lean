-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Layouts.Declaration
import ViveProofs.CoreSyntax.Types.Expression

/-! Four inventory components collect a single physical header for
    each declaration with the designated first word. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Line)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (Item classify importItem)
open Header (bind_iff)

inductive RowKind where
  | alias | layout | fields | binding

namespace RowKind

def word : RowKind → String
  | .alias => "type" | .layout => "layouts" | .fields => "bytefields" | .binding => "bind"

def item : RowKind → Line → Item
  | .alias => .alias | .layout => .layout | .fields => .byteFields | .binding => .binding

def stored (k : RowKind) (file : Inputs) : List Line :=
  (match k with
   | .alias => file.aliases | .layout => file.layouts | .fields => file.byteFields | .binding => file.bindings).toList

private def extract : RowKind → Item → Option Line
  | .alias,.alias ln | .layout,.layout ln | .fields,.byteFields ln | .binding,.binding ln => some ln
  | _,_ => none

private def projection (k : RowKind) : Projection Line where
  view := k.stored
  item := k.extract
  empty_ _ := by cases k <;> rfl
  append_ d started i := by cases k <;> cases i <;> simp [Inputs.append,stored,extract]

def original (k : RowKind) (path : String) (d : Declaration) : Option Line :=
  if d.header.words.head? = some k.word then some (locatedLine path d.header) else none

def lines (k : RowKind) (m : Module) := m.declarations.toList.filterMap (k.original (m.file.getD ""))

private theorem other (k : RowKind) (h : importItem loc dep = .ok (k.item ln)) : False := by
  unfold importItem at h
  cases e : Vive.Std.Library.resolve dep <;> simp only [e,pure_bind] at h
  · split at h <;> cases k <;> cases h
  · cases k <;> cases h

private theorem classify_row {d : Declaration} (k : RowKind) (hdr : d.header.words = k.word :: rest) :
    classify path d = .ok (k.item (locatedLine path d.header)) := by
  have words : (locatedLine path d.header).words = k.word :: rest := hdr
  cases k <;> simp [classify,Declaration.words,hdr,words,word,item] <;> rfl

theorem classify_iff (k : RowKind) : classify path d = .ok (k.item ln) ↔
    d.header.words.head? = some k.word ∧ locatedLine path d.header = ln := by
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
    case h_3 => exact (other k h).elim
    case h_8 => obtain ⟨_,_,h⟩ := bind_iff.mp h; cases k <;> cases h
    all_goals rename_i eq
    all_goals cases k <;> cases h
    all_goals exact ⟨congrArg List.head? eq,rfl⟩
  · rintro ⟨tag,rfl⟩
    cases hdr : d.header.words with
    | nil => simp [hdr] at tag
    | cons a ws =>
      simp [hdr] at tag
      subst a
      exact classify_row k hdr

private theorem selected (k : RowKind) : k.projection.select path d = some ln ↔ classify path d = .ok (k.item ln) := by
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

theorem member (k : RowKind) : line ∈ k.lines m ↔ ∃ d ∈ m.declarations.toList,
    d.header.words.head? = some k.word ∧ locatedLine (m.file.getD "") d.header = line := by
  simp [lines,original]

private theorem original_same (k : RowKind) (h : Layouts.Matches Layouts.SameDecl ds es) :
    es.filterMap (k.original path) = ds.filterMap (k.original path) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hd _ ih =>
    have eq : k.original path b = k.original path a := by rw [original,hd.header,original]
    cases source : k.original path a <;> simp [source,eq,ih]

theorem same (k : RowKind) (h : Layouts.SameUnit a b) : k.lines b = k.lines a := by
  rw [lines,lines,h.file,k.original_same h.decls]

theorem retained (k : RowKind) (h : Layouts.Retains ms ns) : ns.flatMap k.lines = ms.flatMap k.lines := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [k.same hd,ih]

end RowKind
end ViveProofs.CoreSyntax.Linked
