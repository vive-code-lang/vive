-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Reader

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (InputKey)
open scoped Vive.Compiler.Package.WordCodec

private def caller (x : Proc × Bool) := (procedure x.1,x.2)

private theorem pair : Reconstruct caller := by
  rintro ⟨a,b⟩
  change (do
    let ⟨x⟩ : ULift.{0} Proc := ← (fromJson? (toJson a)).map ULift.up
    let ⟨y⟩ : ULift.{0} Bool := ← (fromJson? (toJson b)).map ULift.up
    return (x,y)) = .ok (procedure a,b)
  rw [read_procedure,Roundtrip.restored];rfl

private theorem pair_fixed : Fixed caller := by
  intro j x ok
  cases j <;> try contradiction
  rename_i arr
  rcases arr with ⟨ls⟩
  rcases ls with _ | ⟨lhs,tail⟩
  · contradiction
  rcases tail with _ | ⟨rhs,rest⟩
  · contradiction
  cases rest with
  | nil =>
    change (do
      let ⟨a⟩ : ULift.{0} Proc := ← (fromJson? lhs).map ULift.up
      let ⟨b⟩ : ULift.{0} Bool := ← (fromJson? rhs).map ULift.up
      return (a,b)) = .ok x at ok
    cases a : fromJson? (α := Proc) lhs <;> rw [a] at ok
    · contradiction
    cases b : fromJson? (α := Bool) rhs <;> rw [b] at ok
    · contradiction
    cases ok
    simp [caller,procedure_fixed a]
  | cons _ _ => contradiction

private theorem pair_wire : SameJson caller := by
  rintro ⟨a,b⟩
  change Json.arr #[toJson (procedure a), toJson b] = Json.arr #[toJson a,toJson b]
  rw [write_procedure]

def Inputs.project (s : Inputs) : Inputs := ⟨procedure s.decl,s.code,s.calls.map caller⟩

private theorem projected (p : Proc) : fromJson? (toJson p) = .ok (procedure p) := read_procedure p
private theorem pairs (ps : List (Proc × Bool)) : fromJson? (toJson ps) = .ok (ps.map caller) := pair.list ps
attribute [local simp] projected pairs

theorem inputs_read : Reconstruct Inputs.project := by
  intro x;unfold Inputs.project;restore_fields

theorem inputs_fixed : Fixed Inputs.project := by
  intro j x ok;unpack_read ok
  unfold Inputs.project
  congr 1
  · apply Fixed.field procedure_fixed;assumption
  · apply Fixed.field pair_fixed.list;assumption

theorem inputs_wire : SameJson Inputs.project := by
  intro x;unpack_writers
  simp only [Inputs.project,pair_wire.list]
  rw [write_procedure]

def schema : Text.Schema Inputs := ⟨Inputs.project,inputs_read,inputs_fixed,inputs_wire⟩

def extract (s : Admission.Inputs) : Inputs := ⟨s.decl,s.code,s.calls⟩

def expected (s : Admission.Inputs) := extract (InputKey.normalized s)

private def Keep (k : String) := k = "decl" ∨ k = "code" ∨ k = "calls"

open ViveProofs.Json (field? get get_set object)

private theorem field_eq (s : Admission.Inputs) (key : Keep k) :
    field? (toJson s) k = field? (toJson (extract s)) k := by
  conv => lhs; arg 1; unpack_reader
  conv => rhs; arg 1; unpack_reader
  rw [get,get]
  rcases key with rfl|rfl|rfl <;> rfl

private theorem key_eq (s : Admission.Inputs) (key : Keep k) :
    field? (InputKey.logical s) k = field? (toJson (expected s)) k := by
  have ne : k ≠ "body" := by rcases key with rfl|rfl|rfl <;> decide
  have obj : ViveProofs.Json.Object (toJson (InputKey.normalized s)) := object _
  have name : k ≠ "records" := by rcases key with rfl|rfl|rfl <;> decide
  unfold InputKey.logical
  dsimp only
  split
  · rw [get_set (obj.set _ _),if_neg ne,get_set obj,if_neg name]; exact field_eq _ key
  · rw [get_set obj,if_neg name]; exact field_eq _ key

/-- The elided body field is never read by physical worker recovery. -/
theorem key_read (s : Admission.Inputs) :
    fromJson? (InputKey.logical s) = .ok (expected s).project := by
  have project {α : Type} [FromJson α] (k : String) (valid : Keep k) :
      (InputKey.logical s).getObjValAs? α k = (toJson (expected s)).getObjValAs? α k := by
    unfold Json.getObjValAs? Json.getObjValD
    rw [show ((InputKey.logical s).getObjVal? k).toOption = _ from key_eq s valid]
  have original := inputs_read (expected s)
  conv at original => lhs;unpack_reader
  conv => lhs;unpack_reader
  rw [project "decl" (.inl rfl),project "code" (.inr (.inl rfl)),project "calls" (.inr (.inr rfl))]
  exact original

def printed (s : Admission.Inputs) := Text.certify schema (expected s) (InputKey.logical s).compress

theorem printed_iff (s : Admission.Inputs) :
    (printed s).isOk ↔ Text.read (InputKey.logical s).compress = .ok (expected s).project := Text.certify_iff ..

end ViveProofs.Packages.Codec.Recovery
