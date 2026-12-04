-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Checked
import Vive.Core.Check.Nominals

/-! Every named type constructor in an admitted field has a declaration
    in that catalog. Once the catalog embeds in a linked program, a
    parameter-growth path starting at one of its records stays inside
    the same original declaration inventory. -/
namespace ViveProofs.Packages.Records.Catalog
open Vive.Core
open Typing.Nominals
open Cost.Inline (Embeds)

def Names (rs : List Record) (t : Ty) := ∀ n args, .named n args ∈ terms t → (findDecl? rs Record.name n).isSome

private theorem formed (h : Typing.Formed (findDecl? rs Record.name) ps allow t) : Names rs t := by
  induction h <;> intro name args mem <;> rw [mem_terms] at mem
  case named hit _ _ _ _ _ ih =>
    rcases mem with eq | ⟨t,inside,m⟩
    · cases eq; simp [hit]
    · exact ih t inside name args m
  all_goals simp [parts] at mem
  all_goals rename_i ih; exact ih name args mem

private theorem slot (h : Typing.SlotType rs ps t) : Names rs t := by
  unfold Typing.SlotType at h
  split at h <;> try exact formed h
  all_goals intro name args mem; rw [mem_terms] at mem
  all_goals simp [parts] at mem
  all_goals first | exact formed h name args mem | rw [mem_terms] at mem; simp [parts] at mem

private theorem field (h : Typing.FieldType rs r f) : Names rs f.ty := by
  unfold Typing.FieldType at h
  dsimp only at h
  repeat' first | exact slot h.2 | exact slot h | exact formed h.1 | split at h

def Closed (rs : List Record) := ∀ r ∈ rs, ∀ f ∈ r.fields, Names rs f.ty

theorem declared (h : Check.checkDeclarations p locals mode = .ok rs) : Closed rs := by
  obtain ⟨_,read⟩ := Check.records_checked h
  intro r mem f fm
  have known := Check.record_fields (Check.record_checked read ((Check.declaration_records h).subset mem))
  have ty := Check.field_type (known.2.2 f fm)
  have all := field ty
  unfold Names at all ⊢
  rwa [Check.declaration_lookup h] at all

variable {rs target : List Record}

theorem Closed.edge {edge : TypeGrowth.Edge} (closed : Closed rs) (embed : Embeds rs target) (unique : (target.map Record.name).Nodup)
    (used : edge ∈ dependencies target) (in_ : edge.src.1 ∈ rs.map Record.name) :
    edge ∈ dependencies rs ∧ edge.dst.1 ∈ rs.map Record.name := by
  cases origin_iff.mp used with
  | @field n args key t x r f hr hf loc pos var =>
    obtain ⟨source,from_,name⟩ := List.mem_map.mp in_
    change source.name = r.name at name
    obtain ⟨dst,get,same⟩ := embed _ from_
    rw [name,findDecl?_named unique hr] at get
    cases Option.some.inj get
    obtain ⟨s,kept,eq⟩ := same.slot hf
    rw [←eq] at loc
    obtain ⟨row,read⟩ := Option.isSome_iff_exists.mp (closed _ from_ _ kept _ _ loc)
    obtain ⟨present,label⟩ := findDecl?_member read
    obtain ⟨_,here,params⟩ := embed row present
    rw [label] at here
    rw [←name]
    refine ⟨origin_iff.mpr (.field from_ kept loc ?_ var),List.mem_map.mpr ⟨row,present,label⟩⟩
    rw [here] at pos
    rw [read]
    change (key,t) ∈ row.params.zip args
    rw [params.params]
    exact pos

theorem Closed.path (closed : Closed rs) (embed : Embeds rs target) (unique : (target.map Record.name).Nodup)
    (path : Path (dependencies target) a b) (local_ : a.1 ∈ rs.map Record.name) :
    Path (dependencies rs) a b := by
  induction path with
  | refl => exact .refl
  | link step _ ih =>
    obtain ⟨seen,inside⟩ := closed.edge embed unique step local_
    exact .link seen (ih inside)

def Covered (target : List Record) := ∀ r ∈ target, ∃ rs, Closed rs ∧ Admitted rs ∧ Embeds rs target ∧ r.name ∈ rs.map Record.name

theorem Covered.admitted (h : Covered target) (unique : (target.map Record.name).Nodup) : Admitted target := by
  intro edge used grows back
  have root : edge.src.1 ∈ target.map Record.name := by
    cases origin_iff.mp used
    exact List.mem_map_of_mem (by assumption)
  obtain ⟨r,member,e⟩ := List.mem_map.mp root
  obtain ⟨rs,closed,ok,embed,owned⟩ := h r member
  obtain ⟨step,loc⟩ := closed.edge embed unique used (e ▸ owned)
  exact ok _ step grows (closed.path embed unique back loc)

end ViveProofs.Packages.Records.Catalog
