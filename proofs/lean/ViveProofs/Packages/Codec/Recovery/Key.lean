-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Reader

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (InputKey)
open scoped Vive.Compiler.Package.WordCodec

private theorem plain_row (l : Line) : readRow (InputKey.line l) = .ok (text l) := by
  unfold InputKey.line
  split
  · rename_i row grants
    split
    · rename_i empty
      have no : grants = #[] := Array.isEmpty_iff.mp empty
      subst grants
      change (do return {location := "", content := .text (← fromJson? (toJson row.words)) : Line}) = _
      rw [Roundtrip.restored]; rfl
    · exact read_text _
  · exact read_text l

private theorem plain_slot (s : Slot) : readSlot (InputKey.slot s) = .ok s := by
  unfold InputKey.slot
  split
  · rename_i n ty live
    change (do return {name := ← fromJson? (toJson n), ty := ← fromJson? (toJson ty),
                        live := ← fromJson? (toJson live) : Slot}) = _
    rw [Roundtrip.restored, Roundtrip.restored, Roundtrip.restored]; rfl
  · exact Roundtrip.restored s

private theorem plain_wire (l : Line) : InputKey.line (text l) = InputKey.line l := by
  unfold InputKey.line
  symm
  split
  · rfl
  · split
    · cases l; simp_all [text, Line.words]
    · rfl

private theorem plain_header (d : Proc) :
    readHeader (InputKey.header d) = .ok (procedure d) := by
  unfold InputKey.header
  split
  · simp [readHeader,Json.getArrVal?,Json.getArr?,pure,Except.pure,Except.isOk,Except.toBool,bind,Except.bind,Roundtrip.restored,procedure]
  · exact read_procedure _

private def KeyProc.project : KeyProc → KeyProc := procedure

private theorem keyproc_read : Reconstruct KeyProc.project := by
  intro d
  change Proc at d
  change (do
    let h ← readHeader (InputKey.header {d with body := #[], args := [], locals := []})
    let rows ← (d.body.map InputKey.line).mapM readRow
    let args ← (d.args.toArray.map InputKey.slot).mapM readSlot
    let locals ← (d.locals.toArray.map InputKey.slot).mapM readSlot
    return procedure {h with body := rows, args := args.toList, locals := locals.toList}) = .ok (procedure d)
  letI : ToJson Line := ⟨InputKey.line⟩
  letI : FromJson Line := ⟨readRow⟩
  have rows := Reconstruct.array (show Reconstruct text from plain_row) d.body
  change (d.body.map InputKey.line).mapM readRow = .ok (d.body.map text) at rows
  have slots := ViveProofs.Json.array _ _ plain_slot
  rw [plain_header, rows, slots, slots]
  exact congrArg Except.ok (procedure_stable d)

private theorem keyproc_fixed : Fixed KeyProc.project := by
  intro j x h
  unpack_read h
  exact procedure_stable _

private theorem keyproc_wire : SameJson KeyProc.project := by
  intro d
  change InputKey.procedure (procedure d) = InputKey.procedure d
  simp [InputKey.procedure,procedure,Array.map_map,Function.comp_def,plain_wire]

private def caller (x : KeyProc × Bool) := (KeyProc.project x.1,x.2)

private theorem pair : Reconstruct caller := by
  rintro ⟨a,b⟩
  change (do
    let ⟨x⟩ : ULift.{0} KeyProc := ← (fromJson? (toJson a)).map ULift.up
    let ⟨y⟩ : ULift.{0} Bool := ← (fromJson? (toJson b)).map ULift.up
    return (x,y)) = .ok (KeyProc.project a,b)
  rw [keyproc_read,Roundtrip.restored];rfl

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
      let ⟨a⟩ : ULift.{0} KeyProc := ← (fromJson? lhs).map ULift.up
      let ⟨b⟩ : ULift.{0} Bool := ← (fromJson? rhs).map ULift.up
      return (a,b)) = .ok x at ok
    cases a : fromJson? (α := KeyProc) lhs <;> rw [a] at ok
    · contradiction
    cases b : fromJson? (α := Bool) rhs <;> rw [b] at ok
    · contradiction
    cases ok
    simp [caller,keyproc_fixed a]
  | cons _ _ => contradiction

private theorem pair_wire : SameJson caller := by
  rintro ⟨a,b⟩
  change Json.arr #[toJson (KeyProc.project a), toJson b] = Json.arr #[toJson a,toJson b]
  rw [keyproc_wire]

def Inputs.project (s : Inputs) : Inputs := ⟨KeyProc.project s.decl,s.code,s.calls.map caller⟩

private theorem projected (p : KeyProc) : fromJson? (toJson p) = .ok (KeyProc.project p) := keyproc_read p
private theorem pairs (ps : List (KeyProc × Bool)) : fromJson? (toJson ps) = .ok (ps.map caller) := pair.list ps
attribute [local simp] projected pairs

theorem inputs_read : Reconstruct Inputs.project := by
  intro x;unfold Inputs.project;restore_fields

theorem inputs_fixed : Fixed Inputs.project := by
  intro j x ok;unpack_read ok
  unfold Inputs.project
  congr 1
  · apply Fixed.field keyproc_fixed;assumption
  · apply Fixed.field pair_fixed.list;assumption

theorem inputs_wire : SameJson Inputs.project := by
  intro x;unpack_writers
  simp only [Inputs.project,pair_wire.list]
  rw [keyproc_wire]

def schema : Text.Schema Inputs := ⟨Inputs.project,inputs_read,inputs_fixed,inputs_wire⟩

def extract (s : Admission.Inputs) : Inputs := ⟨s.decl,s.code,s.calls⟩

def expected (s : Admission.Inputs) := extract (InputKey.normalized s)

private def Keep (k : String) := k = "decl" ∨ k = "code" ∨ k = "calls"

open ViveProofs.Json (field? get)

private theorem key_eq (s : Admission.Inputs) (key : Keep k) :
    field? (InputKey.logical s) k = field? (toJson (expected s)) k := by
  unfold InputKey.logical
  conv => rhs; arg 1; unpack_reader
  rw [get,get]
  rcases key with rfl|rfl|rfl <;> rfl

/-- The normalized declaration retains the body-visible frame. -/
theorem key_body (s : Admission.Inputs) :
    ValueInputs.bodyScope (InputKey.normalized s).decl = InputKey.withoutLocations (ValueInputs.bodyScope s.decl) := by
  change ValueInputs.bodyScope (InputKey.withoutLocations s.decl) = _
  unfold InputKey.withoutLocations ValueInputs.bodyScope
  split
  · rfl
  simp only [InputKey.withoutLocations,List.map_map,Function.comp_def,Id.run,pure,bind]
  congr 1
  apply List.map_congr_left
  intro slot _
  split <;> rfl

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
