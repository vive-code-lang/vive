-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Permissions

/-! The logical call contract projected onto a Core signature.
    An edit binds its physical slot, and a take names the consumed
    input. Unmarked inputs select read-only formal positions. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter Ports Schema)
open Vive.Source (Signature LogicalCall)

def namesWith (xs : List Parameter) (mode : String) :=
  (xs.filter (·.mode == mode)).map Parameter.name

def contract (p : Ports) : LogicalCall :=
  {consumed := .ofList (namesWith p.declared "take"),
   defaults? := Schema.inputDefaults? p.declared,
   inputPaths? := Schema.inputPaths? (p.declared.filter (·.mode != "out")),
   success := p.outputs.map Parameter.name, failure := p.failure.map Prod.fst}

private theorem filter_mark (xs : List Parameter) (mark : String) (live : mark ≠ "out") :
    (xs.filter (·.mode != "out")).filter (·.mode == mark) = xs.filter (·.mode == mark) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hidden : x.mode = "out"
    · simpa [hidden,Ne.symm live] using ih
    · by_cases yes : x.mode = mark <;> simp [yes,hidden,live,ih]

theorem logical_contract (p : Ports) (d : PlaceTypes) (frame : Signature) :
    ((p.schema d).enrich frame).logical = some (contract p) := by
  simp only [Schema.enrich,Schema.taken,Ports.schema,contract,namesWith]
  rw [filter_mark _ _ (by decide)]

theorem input_marker (p : Ports) (d : PlaceTypes) (n : String) :
    n ∈ ((p.schema d).inputs.filter (·.mode.isEmpty)).map Parameter.name ↔
    ∃ x ∈ p.declared, x.mode.isEmpty ∧ x.name = n := by
  simp [Ports.schema,List.mem_map,and_assoc]
  constructor
  · rintro ⟨x,mem,h,_,e⟩; exact ⟨x,mem,h,e⟩
  · rintro ⟨x,mem,plain,eq⟩
    refine ⟨x,mem,plain,?_,eq⟩
    intro bad
    rw [bad] at plain
    have no : "out".isEmpty = false := by decide
    rw [no] at plain
    cases plain

def ReadOnly (p : Ports) (f : Signature) (i : Nat) :=
  ∃ slot, (slot,i) ∈ f.formals.zipIdx ∧ ∃ x ∈ p.declared, x.mode.isEmpty ∧ x.name = slot.name

private theorem slot_mode (h : Schema.slot s x vacant = .slot f) :
    f.name = x.name ∧ (f.mode = .read ↔ vacant = false ∧ x.mode.isEmpty) := by
  unfold Schema.slot Vive.Surface.Frame.Logical.slotMode at h
  cases h
  cases vacant <;> cases empty : x.mode.isEmpty <;>
    by_cases val : x.mode = "val" <;> by_cases edit : x.mode = "edit" <;> simp [empty,val,edit]

theorem edit_slot (h : Schema.slot s x vacant = .slot f) : f.mode = .edit ↔ x.mode = "edit" := by
  unfold Schema.slot Vive.Surface.Frame.Logical.slotMode at h
  cases h
  by_cases edit : x.mode = "edit"
  · simp [edit,show "edit".isEmpty = false by decide]
  · by_cases val : x.mode = "val" <;> cases empty : x.mode.isEmpty <;> cases vacant <;> simp [val,empty,edit]

private theorem input_access {p : Ports} (valid : Legal (p.schema d)) (member : f ∈ (p.schema d).frame.formals) :
    f.mode = .read ↔ ∃ x ∈ p.declared, x.mode.isEmpty ∧ x.name = f.name := by
  obtain ⟨field,here,eq⟩ := List.mem_filterMap.mp member
  have item : field = .slot f := by cases field <;> cases eq; rfl
  subst field
  rcases List.mem_append.mp here with input | added
  · obtain ⟨x,mem,decl⟩ := List.mem_map.mp input
    obtain ⟨same,role⟩ := slot_mode decl
    rw [same,role]
    constructor
    · exact fun h => ⟨x,mem,h.2,rfl⟩
    · rintro ⟨y,old,ordinary,key⟩
      have found := original valid old
      rw [key,original valid mem] at found
      cases Option.some.inj found
      have live : x.mode ≠ "out" := fun out => by rw [out] at ordinary; contradiction
      exact ⟨by simp [live],ordinary⟩
  · obtain ⟨x,mem,decl⟩ := List.mem_map.mp added
    obtain ⟨same,role⟩ := slot_mode decl
    rw [same,role]
    constructor
    · simp
    · rintro ⟨y,old,_,key⟩
      exact ((added_fresh mem) (List.mem_map.mpr ⟨y,old,key⟩)).elim

theorem readOnly_iff (p : Ports) (d : PlaceTypes) (valid : Legal (p.schema d)) :
    let s := p.schema d
    i ∈ (s.enrich s.frame).requiredReadOnly ↔ ReadOnly p s.frame i := by
  change i ∈ (p.schema d).frame.requiredReadOnly ↔ _
  simp only [Signature.requiredReadOnly,ReadOnly,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨f,j,mem,hit⟩
    split at hit
    · cases hit
      exact ⟨f,mem,(input_access valid (List.fst_mem_of_mem_zipIdx mem)).mp (beq_iff_eq.mp (by assumption))⟩
    · contradiction
  · rintro ⟨f,mem,ordinary⟩
    have mode : f.mode = .read := (input_access valid (List.fst_mem_of_mem_zipIdx mem)).mpr ordinary
    exact ⟨f,i,mem,by simp [mode]⟩

theorem retains_formals (p : Ports) (d : PlaceTypes) (f : Signature) :
    let r := (p.schema d).enrich f
    r.formals = f.formals ∧ r.ok = f.ok ∧ r.err = f.err := ⟨rfl,rfl,rfl⟩

end ViveProofs.Parser.Headers
