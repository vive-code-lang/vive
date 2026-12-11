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
  unfold Unbound at h
  unfold Typing.writeRoots
  split <;> try rfl
  all_goals simp [loanSource,h]

theorem Unbound.write (h : Unbound g) (op : Op) (i : Nat) : writeState g op i = creates g.caller op (g.ty i) := by
  have src := h.writeRoots op i
  unfold Unbound at h
  have loan (r) : issued g i r = .loan r := by simp [issued,h]
  unfold writeState creates
  simp only [src,h,loan,Option.isNone_none,↓reduceIte]
  cases root : loanSource op (g.ty i) <;> simp [pure,bind,Id.run] <;> repeat' first | rfl | split | contradiction

def localOp (op : Op) := !(op matches .call .. | .bank .cleanup)

def run (d : Proc) (ty : Nat → Ty) (f : Frame) (op : Op) (taken : SlotState := .vacant) : Frame :=
  if restoresOctets op then f else applyChanges f (changes op (fun i => creates d op (ty i)) taken)

theorem ordinary (h : localOp op) (restoring : ¬restoresOctets op) : edits op := by
  unfold edits
  split <;> first | contradiction | rfl

theorem restored (h : restoresOctets op) : result g f op ok = f := by
  unfold restoresOctets at h
  split at h <;> first | contradiction | rfl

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
  unfold Apart
  split
  · exact h.1
  · rename_i a b
    rintro rfl
    change g.ty a = .cell (g.ty a) at h
    have diff := congrArg sizeOf h
    simp at diff
  · exact (List.nodup_cons.mp h.1).1
  · exact (List.nodup_cons.mp h.1).1
  · trivial

theorem local_eq (r : ReadMap) (op : Op) : localOp (r.operation op) = localOp op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem restores_eq (r : ReadMap) (op : Op) : restoresOctets (r.operation op) = restoresOctets op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem apart_eq (r : ReadMap) (op : Op) : Apart (r.operation op) = Apart op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  case' caseOf _ _ _ loan => cases loan
  all_goals simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand,Apart]
  all_goals rw [map_places] <;> intro h <;> cases h

theorem run_eq (r : ReadMap) (op : Op) (same : ∀ i, creates d op (ty i) = creates d' (r.operation op) (ty' i)) :
    run d ty f op t = run d' ty' f (r.operation op) t := by
  simp only [run,restores_eq,changes_remap,same]

end Vive.Core.Typing.Plain
