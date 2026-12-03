-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Inventory
import ViveProofs.CoreSyntax.Types.Expression

/-! All physical bytefield headers enter the corresponding module
    inventory at the original source location and in source order. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (Line)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (Item classify importItem)
open Linked (Projection)
open Header (bind_iff)

private def line? : Item → Option Line
  | .byteFields ln => some ln
  | _ => none

private def projection : Projection Line where
  view f := f.byteFields.toList
  item := line?
  empty_ _ := rfl
  append_ doc started i := by cases i <;> simp [Inputs.append,line?]

def original (path : String) (d : Declaration) : Option Line :=
  if d.header.words.head? = some "bytefields" then some (locatedLine path d.header) else none

def lines (m : Module) := m.declarations.toList.filterMap (original (m.file.getD ""))

private theorem other (h : importItem loc dep = .ok (.byteFields ln)) : False := by
  unfold importItem at h
  cases e : Vive.Std.Library.resolve dep <;> simp only [e,pure_bind] at h
  · split at h <;> cases h
  · cases h

private theorem classify_row {d : Declaration} (hdr : d.header.words = "bytefields" :: rest) :
    classify path d = .ok (.byteFields (locatedLine path d.header)) := by
  have words : (locatedLine path d.header).words = "bytefields" :: rest := hdr
  simp [classify,Declaration.words,hdr,words]
  rfl

theorem byte_item_iff : classify path d = .ok (.byteFields ln) ↔
    d.header.words.head? = some "bytefields" ∧ locatedLine path d.header = ln := by
  constructor
  · intro h
    unfold classify at h
    dsimp only at h
    split at h
    · repeat' split at h
      all_goals cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    · cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    all_goals first | (cases h; done) | exact (other h).elim | (obtain ⟨_,_,h⟩ := bind_iff.mp h; cases h; done) | skip
    rename_i rest eq
    change d.header.words = "bytefields" :: rest at eq
    cases h
    simp [eq]
  · rintro ⟨tag,rfl⟩
    cases hdr : d.header.words with
    | nil => simp [hdr] at tag
    | cons a ws =>
      simp [hdr] at tag
      subst a
      exact classify_row hdr

private theorem selected : projection.select path d = some ln ↔ classify path d = .ok (.byteFields ln) := by
  unfold Projection.select
  cases classify path d with
  | error e => simp [Except.toOption]
  | ok i => cases i <;> simp [Except.toOption,projection,line?]

private theorem select (path : String) (d : Declaration) : projection.select path d = original path d := by
  apply Option.ext
  intro x
  simp [original,selected,byte_item_iff]

theorem inventory (h : parseModule m = .ok f) : f.byteFields.toList = lines m := by
  obtain ⟨src,rows⟩ := projection.inventory h
  rw [src,funext (select _)] at rows
  exact rows

theorem inventories {modules : List Module} {files : List Inputs} (run : modules.mapM parseModule = .ok files) :
    files.flatMap (fun f => f.byteFields.toList) = modules.flatMap lines := by
  have reps := (Types.each_iff parseModule).mp run
  clear run
  induction reps with
  | nil => rfl
  | cons a _ ih => simp [inventory a,ih]

theorem lines_member : line ∈ lines m ↔ ∃ d ∈ m.declarations.toList,
    d.header.words.head? = some "bytefields" ∧ locatedLine (m.file.getD "") d.header = line := by
  simp [lines,original]

end ViveProofs.CoreSyntax.Physical.Bytes
