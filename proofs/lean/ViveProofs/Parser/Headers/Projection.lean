-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Schema

/-! The logical call contract projected onto a Core signature.
    Edit and consumption claims are the named source markers in
    declaration order. Unmarked input names select the read-only
    formal positions in the checked Core frame. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter Ports Schema)
open Vive.Source (Signature LogicalCall)

def namesWith (xs : List Parameter) (mode : String) :=
  (xs.filter (·.mode == mode)).map Parameter.name

def contract (p : Ports) : LogicalCall :=
  {edits := namesWith p.declared "edit", consumed := namesWith p.declared "take",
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
  rw [filter_mark _ _ (by decide),filter_mark _ _ (by decide)]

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

theorem readOnly_iff (p : Ports) (d : PlaceTypes) (f : Signature) :
    i ∈ ((p.schema d).enrich f).requiredReadOnly ↔ ReadOnly p f i := by
  simp [Schema.enrich,Schema.readOnlyNames,Std.HashSet.contains_ofList,ReadOnly,List.mem_filterMap,Prod.exists,input_marker,and_assoc]

theorem retains_formals (p : Ports) (d : PlaceTypes) (f : Signature) :
    let r := (p.schema d).enrich f
    r.formals = f.formals ∧ r.ok = f.ok ∧ r.err = f.err := ⟨rfl,rfl,rfl⟩

end ViveProofs.Parser.Headers
