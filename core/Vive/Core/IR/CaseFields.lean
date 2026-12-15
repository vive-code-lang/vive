-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record

/-! Preserve the case names and physical field numbers while specializing
either one payload or all alternatives in declaration order. -/
namespace Vive.Core

/-- All alternatives in declaration order, with physical field numbers. -/
def Record.casesAt (r : Record) (args : List Ty) : List (String × List (Field × Nat)) :=
  r.cases.zipIdx.map fun (tag,i) => (tag.1,r.caseFields args i)

private abbrev Arm := String × List (Field × Nat)

private def collect (fields : List Field) (first : Nat) (acc : List Arm) :
    List (String × Nat) → List Arm
  | [] => acc.reverse
  | (n,k) :: more =>
    collect (fields.drop k) (first+k) ((n,(fields.take k).zipIdx first) :: acc) more

private theorem collect_eq (tags : List (String × Nat)) (fs : List Field) (i : Nat) (acc : List Arm) :
    collect fs i acc tags = acc.reverse ++ tags.zipIdx.map fun (tag,j) =>
      let offset := ((tags.take j).map Prod.snd).sum
      (tag.1,((fs.drop offset).take tags[j]!.2).zipIdx (i+offset)) := by
  induction tags generalizing i fs acc with
  | nil => simp [collect]
  | cons h tags ih =>
    rcases h with ⟨name,count⟩
    rw [collect,ih,List.zipIdx_cons']
    simp [getElem!_def,List.map_map,Function.comp_def,List.drop_drop,Nat.add_assoc]

/-- Specialize the fields once and then consume one prefix per alternative. -/
private def allArms (r : Record) (args : List Ty) : List Arm :=
  if r.cases.isEmpty then [] else collect (r.fieldsAt args) 0 [] r.cases

@[csimp] private theorem Record.casesAt_eq : Record.casesAt = allArms := by
  funext r args
  unfold Record.casesAt allArms
  split <;> simp_all [collect_eq,Record.caseFields]

/-- Find the first field and the payload width in one pass. -/
private def caseRange (tag first : Nat) : List (String × Nat) → Nat × Nat
  | [] => (first,0)
  | (_,n) :: rest => match tag with
    | 0 => (first,n)
    | i+1 => caseRange i (first+n) rest

private theorem caseRange_eq (tags : List (String × Nat)) (tag first : Nat) :
    caseRange tag first tags = (first + ((tags.take tag).map Prod.snd).sum,tags[tag]!.2) := by
  induction tags generalizing tag first with
  | nil => simp [caseRange,getElem!_def]; rfl
  | cons x xs ih => cases x; cases tag <;> simp [caseRange,ih,Nat.add_assoc,getElem!_def]

/-- The end of the case table is the full payload width. -/
def Record.payloadCount (r : Record) := (caseRange r.cases.length 0 r.cases).1

theorem Record.payloadCount_eq (r : Record) : r.payloadCount = (r.cases.map Prod.snd).sum := by
  simp [payloadCount,caseRange_eq]

/-- Specialize only the fields of the selected alternative. -/
private def Record.armFields (r : Record) (args : List Ty) (tag : Nat) : List (Field × Nat) :=
  let (first,count) := caseRange tag 0 r.cases
  let fields := (r.fields.drop first).take count
  let selected := if args.isEmpty then fields else
    let bindings := r.params.zip args
    fields.map fun f => {f with ty := f.ty.subst bindings}
  selected.zipIdx first

@[csimp] private theorem Record.caseFields_eq : Record.caseFields = Record.armFields := by
  funext r args tag
  cases args <;> simp [armFields,caseFields,fieldsAt,Ty.subst_empty,caseRange_eq,
    List.map_drop,List.map_take]

/-- Payload types for every tag, in declaration order. -/
def Record.payloadTypes (r : Record) (args : List Ty) : List (List Ty) :=
  (r.casesAt args).map fun (_,fields) => fields.map (·.1.ty)

@[simp] theorem Record.payloadTypes_length (r : Record) (args : List Ty) :
    (r.payloadTypes args).length = r.cases.length := by
  simp [payloadTypes,casesAt]

theorem Record.payloadTypes_at (r : Record) (args : List Ty) (tag : Nat) :
    (r.payloadTypes args)[tag]? = (r.cases[tag]?).map (fun _ => (r.caseFields args tag).map (·.1.ty)) := by
  simp only [payloadTypes,casesAt,List.getElem?_map,List.getElem?_zipIdx]
  cases r.cases[tag]? <;> simp

end Vive.Core
