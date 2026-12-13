-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.HeaderRows
import ViveProofs.CoreSyntax.Physical.Nominal.Start

/-! Each recognized nominal header is collected once, with its
    original location, in module and declaration order. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (Module Declaration)
open Vive.Frontend (RecordHeader Inputs parseModule locatedLine locatedRecord)
open Vive.Frontend.Inputs (classify importItem nominalHead)
open Linked (Projection)
open Header (bind_iff)

private theorem other (h : importItem loc dep = .ok (.record ln)) : False := by
  unfold importItem at h
  cases e : Vive.Std.Library.resolve dep <;> simp only [e,pure_bind] at h
  · split at h <;> cases h
  · cases h

theorem classify_iff : classify path d = .ok (.record ln) ↔ Start d.header.words ∧ locatedRecord path d = ln := by
  have words : (locatedLine path d.header).words = d.header.words := rfl
  constructor
  · intro h
    unfold classify at h
    dsimp only at h
    split at h
    · repeat' split at h
      all_goals cases h
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    · rename_i kind
      cases h
      exact ⟨start_iff.mp kind,rfl⟩
    obtain ⟨_,_,h⟩ := bind_iff.mp h
    split at h
    all_goals first
    | exact (other h).elim
    | obtain ⟨_,_,h⟩ := bind_iff.mp h; cases h
    | cases h
  · rintro ⟨head,rfl⟩
    simp [classify,words,head.nonproc,start_iff.mpr head]; rfl

def get (f : Inputs) := f.records.toList

private def collect : Projection RecordHeader where
  view := get
  item := fun i => if let .record l := i then some l else none
  empty_ _ _ _ := rfl
  append_ _ _ i := by cases i <;> simp [Inputs.append,get]

def pick (path : String) (d : Declaration) :=
  if nominalHead d.header.words then some (locatedRecord path d) else none

def lines (m : Module) := m.declarations.toList.filterMap (pick (m.file.getD ""))

private theorem selected : collect.select path d = some ln ↔ classify path d = .ok (.record ln) := by
  unfold Projection.select
  cases classify path d with
  | error e => simp [Except.toOption]
  | ok i => cases i <;> simp [Except.toOption,collect]

private theorem select (path : String) (d : Declaration) : collect.select path d = pick path d := by
  apply Option.ext
  intro x
  simp [pick,selected,classify_iff,start_iff]

theorem inventory (h : parseModule m = .ok f) : get f = lines m := by
  obtain ⟨src,rows⟩ := collect.inventory h
  rw [src,funext (select _)] at rows
  exact rows

theorem member : line ∈ lines m ↔ ∃ d ∈ m.declarations.toList,
    Start d.header.words ∧ locatedRecord (m.file.getD "") d = line := by
  simp [lines,List.mem_filterMap,pick,start_iff]

private theorem preserved (h : Layouts.Matches Layouts.SameDecl ds es) :
    es.filterMap (pick path) = ds.filterMap (pick path) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hd _ ih =>
    have eq : pick path b = pick path a := by
      change pick path (Layouts.meta b) = pick path (Layouts.meta a)
      rw [hd.info]
    cases src : pick path a <;> simp [src,eq,ih]

theorem same (h : Layouts.SameUnit a b) : lines b = lines a := by
  rw [lines,lines,h.file,preserved h.decls]

abbrev rows := Linked.HeaderRows.source lines

theorem retained (h : Layouts.Retains ms ns) : rows ns = rows ms := Linked.HeaderRows.retained _ same h

end ViveProofs.CoreSyntax.Physical.Nominal
