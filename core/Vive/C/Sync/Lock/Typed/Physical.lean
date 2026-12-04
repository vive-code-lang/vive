-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Posting

/-! Account for the reference memory and protected value at each interaction in the common trace. Each completed path makes exactly one capacity request. Both the successful and refused acquisitions recover the prior element credits, with one additional allocation attempt. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference (Memory)
variable {policy : Core.RunPolicy} {base : Table} {actor : Nat} {cfg : Config} {m : Memory} {ids : Keys} {n : UInt64} (lib : Shared.Checked text)

def returnedMem (m : Memory) := {m with attempts := m.attempts+1}
def charged (m : Memory) := {returnedMem m with held := m.held+1}
def needed : PathKind → Bool | .exhausted => false | _ => true
def admits (base : Table) (ids : Keys) : PathKind → Prop
  | .worked .. => base ids.lock = none ∧ ids.lock ≠ 0
  | _ => True
def Valid (policy : Core.RunPolicy) (m : Memory) (base : Table) (ids : Keys) (k : PathKind) :=
  (Core.Reference.request policy m 1).1 = needed k ∧ admits base ids k

private theorem current (choose : (Core.Reference.request policy m 1).1 = ok) :
    (Core.Reference.request policy m 1).2 = if ok then charged m else returnedMem m := by
  rw [←choose]
  unfold Core.Reference.request
  simp only [Nat.reduceBEq,Bool.false_eq_true,↓reduceIte]
  split <;> rfl

private theorem freed : Core.Reference.Library.SharedCell.dispose (charged m) = returnedMem m := by
  simp [charged,Core.Reference.Library.SharedCell.dispose,returnedMem]

private theorem initStep (choose : (Core.Reference.request policy m 1).1 = ok) :
    Move text base actor policy ⟨m,base⟩ (init ok) ⟨if ok then charged m else returnedMem m,base⟩ := by
  rw [←current choose]
  exact .local_ choose

private theorem emptyBuffer (w : UInt64) : Steps text base actor policy ⟨charged m,base⟩ (free w) ⟨returnedMem m,base⟩ := by
  rw [←freed]
  exact .cons (.local_ True.intro) (.cons (.local_ True.intro) .nil)

include lib

private theorem edited (val next_ wait : UInt64) :
    Steps text base actor policy ⟨m,heldAt base ids.lock val⟩ (update (values cfg n ids) wait val next_)
      ⟨m,heldAt base ids.lock next_⟩ :=
  .cons (.posted (lock lib val)) (.cons (.local_ True.intro) (.cons (.local_ True.intro) (.cons (.posted (unlock lib)) .nil)))

private theorem another (b : Bool) :
    Steps text base actor policy ⟨m,heldAt base ids.lock (cfg.edited n)⟩ (again (values cfg n ids) b)
      ⟨m,heldAt base ids.lock (cfg.final_ n b)⟩ := by
  cases b
  · exact .cons (.posted (delayed lib _)) .nil
  · exact edited lib _ _ _

private theorem editing (b : Bool) :
    Steps text base actor policy ⟨m,heldAt base ids.lock cfg.initial⟩ (edits (values cfg n ids) b)
      ⟨m,heldAt base ids.lock (cfg.final_ n b) none 0⟩ :=
  ((edited lib _ _ _).append (another lib b)).append (.cons (.posted (relinquish lib _)) .nil)

private theorem retirement (b : Bool) (room : base ids.lock = none) :
    Steps text base actor policy ⟨charged m,heldAt base ids.lock (cfg.final_ n b) none 0⟩ (retire (values cfg n ids) b) ⟨returnedMem m,base⟩ := by
  cases b <;> exact .cons (.posted (close lib room)) (emptyBuffer _)

theorem steps (ok : Valid policy m base ids k) :
    Steps text base actor policy ⟨m,base⟩ (messages (values cfg n ids) k) ⟨returnedMem m,base⟩ := by
  cases k with
  | exhausted => exact .cons (initStep ok.1) .nil
  | refused => exact .cons (initStep ok.1) (.cons (.local_ True.intro) (.cons (.posted (refuse lib)) (emptyBuffer _)))
  | worked l b r =>
    let before : Store := ⟨charged m,heldAt base ids.lock cfg.initial⟩
    let after_ : Store := ⟨charged m,heldAt base ids.lock (cfg.final_ n b) none 0⟩
    let vals := values cfg n ids
    have start : Steps text base actor policy ⟨m,base⟩ (create vals (some ids.lock)) before :=
      .cons (initStep ok.1) (.cons (.local_ True.intro) (.cons (.posted (make lib ok.2.1 ok.2.2)) .nil))
    have waiting : Move text base actor policy before (busy vals 1) before := .posted (delayed lib _)
    have retry : Move text base actor policy after_ (stale vals) after_ := .posted (postponed lib _)
    exact (((start.append (waiting.repeat_ l)).append (editing lib b)).append (retry.repeat_ r)).append (retirement lib b ok.2.1)

end Vive.C.Sync.Lock.Typed
