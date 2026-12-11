-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta
import Vive.Core.Typing.Operands

/-! In a frame with no named origins, the initial state of a write
    is determined by the instruction. A direct loan retains its backing
    slot, and an opened child may also retain its bound. -/
namespace Vive.Core.Typing.Plain

def Unbound (g : Env) := ∀ i, g.roots i = none

def creates (d : Proc) (op : Op) (ty : Ty) : SlotState := Id.run do
  if let .openSlice _ a start count := op then
    if let some first := ChildLoans.window? d a start count then return .child a first
  return (loanSource op ty).elim .live .loan

theorem Unbound.writeRoots (h : Unbound g) (op : Op) (i : Nat) : Typing.writeRoots g op i = loanSource op (g.ty i) := by
  cases op
  case' caseOf _ _ _ loan => cases loan
  case unpack | caseOf.false =>
    dsimp only [Typing.writeRoots,loanSource]
    rw [h]
    split <;> rfl
  all_goals rfl

theorem Unbound.write (h : Unbound g) (op : Op) (i : Nat) : writeState g op i = creates g.caller op (g.ty i) := by
  have home : (if let some src := Typing.writeRoots g op i then issued g i src else (g.roots i).elim .live .loan) =
      (loanSource op (g.ty i)).elim .live .loan := by
    rw [h.writeRoots]
    cases loanSource op (g.ty i) <;> simp [issued,h i]
  cases op
  case openSlice _ a start count =>
    dsimp only [writeState,creates,Id.run]
    rw [h i] at home ⊢
    cases ChildLoans.window? g.caller a start count <;> first | rfl | exact home
  all_goals exact home

def localOp (op : Op) := !(op matches .call .. | .bank .cleanup)

def run (d : Proc) (ty : Nat → Ty) (f : Frame) (op : Op) (taken : SlotState := .vacant) : Frame :=
  if restoresOctets op then f else applyChanges f (changes op (fun i => creates d op (ty i)) taken)

theorem ordinary (h : localOp op) (restoring : ¬restoresOctets op) : edits op := by
  cases op
  case' object o | bank o => cases o
  all_goals first | rfl | contradiction

theorem restored (h : restoresOctets op) : result g f op ok = f := by
  cases op <;> try contradiction
  case' object o => cases o <;> try contradiction
  all_goals rfl

theorem Unbound.result (h : Unbound g) (primitive : localOp op) :
    Typing.result g f op true = run g.caller g.ty f op (takeState g f op) := by
  unfold run
  split
  · exact restored (by assumption)
  rw [result_edits (ordinary primitive (by assumption)),funext (h.write op)]

theorem failure (local_ : localOp op) : result g f op false = f := by
  by_cases restoring : restoresOctets op
  · exact restored restoring
  exact refusal_edits (ordinary local_ restoring)

def Apart : Op → Prop
  | .move a b | .cellTake a b => a ≠ b
  | .unpack a ids | .caseOf a _ ids false => a ∉ ids
  | _ => True

theorem apart_of_shape (h : Shape g op) : Apart op := by
  cases op
  case move => exact h.1
  case cellTake a b =>
    rintro rfl
    change g.ty a = .cell (g.ty a) at h
    have diff := congrArg sizeOf h
    simp at diff
  case' caseOf _ _ _ loan => cases loan
  case unpack | caseOf.false => exact (List.nodup_cons.mp h.1).1
  all_goals exact True.intro

private theorem mapped (r : ReadMap) (op : Op) :
    (localOp (r.operation op), restoresOctets (r.operation op), Apart (r.operation op)) =
      (localOp op, restoresOctets op, Apart op) := by
  cases op
  case' destination o | object o | host o | protocol o | bank o => cases o
  case' caseOf _ _ _ loan => cases loan
  case unpack | caseOf.false =>
    dsimp only [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,ReadMap.operand,Apart]
    simp only [List.mapM_id]
    rw [map_places (role := .write) (by intro eq; cases eq)] <;> rfl
  all_goals rfl

theorem local_eq (r : ReadMap) (op : Op) : localOp (r.operation op) = localOp op :=
  congrArg Prod.fst (mapped r op)

theorem restores_eq (r : ReadMap) (op : Op) : restoresOctets (r.operation op) = restoresOctets op :=
  congrArg (fun x => x.2.1) (mapped r op)

theorem apart_eq (r : ReadMap) (op : Op) : Apart (r.operation op) = Apart op :=
  congrArg (fun x => x.2.2) (mapped r op)

theorem run_eq (r : ReadMap) (op : Op) (same : ∀ i, creates d op (ty i) = creates d' (r.operation op) (ty' i)) :
    run d ty f op t = run d' ty' f (r.operation op) t := by
  simp only [run,restores_eq,changes_remap,same]

end Vive.Core.Typing.Plain
