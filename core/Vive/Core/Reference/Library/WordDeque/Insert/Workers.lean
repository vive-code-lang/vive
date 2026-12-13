-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Insert.Slots
import Vive.Core.Reference.Library.WordDeque.Hole.Reader

/-! Connect the growth and vacancy-shift call frames to their
    respective worker contracts under the current allocation state. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Insert
open Adapter

variable {q : Operation} {s : Label}
private def initialGrow : Frame := #[atom .original,reg .oldHead,reg .oldCap]
private def grown : Frame := #[atom .usable,reg .head,reg .cap]
private def grow (c : Reserve.Grow.Certificate p proc α) (h : s.full) :
    Summary (env (α:=α) q (s := s)) p (entry (env q) proc initialGrow) 0 :=
  ⟨s.granted,grown,1,⟨c.cost.fixed,0⟩,false,fun x => by
    have run : Returns p x.val.policy c.cost.fixed (Machine.frame proc (Reserve.Grow.args x.val.deq)) x.val.mem
        (Reserve.grow x.val.toRequest).ok (Reserve.Grow.args (Reserve.grow x.val.toRequest).deq) (Reserve.grow x.val.toRequest).mem := c.executes x.val.toRequest
    rw [x.grant,←x.grown h] at run
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]; exact run,by intro no; contradiction⟩

def firstMark : Side → Mark | .front => .prior | .back => .tail
private def step : Side → Slot | .front => lit 1 | .back => reg .reverse
private def left : Side → Slot | .front => reg .a | .back => reg .remaining

private def before (end_ : Side) : Frame := #[atom .usable,reg (firstMark end_),step end_,left end_,reg .cap]
private def after (end_ : Side) : Frame := #[atom .shifted,reg .target,step end_,lit 0,reg .cap]

private theorem start (x : Input α s) :
    (env .insert x).slots (before (s.side .insert)) = Operation.insert.before x.val := by
  rw [x.side .insert]
  unfold Operation.before Operation.firstPos Operation.stride Operation.units
  cases Operation.insert.side x.val
  · simp only [↓reduceIte,Operation.index,UInt64.ofNat_toNat]; rfl
  · rfl
private theorem arrived (x : Input α s) :
    (env .insert x).slots (after (s.side .insert)) = Operation.insert.after x.val := by
  rw [x.side .insert]
  unfold Operation.after Operation.stride
  cases Operation.insert.side x.val <;> rfl

private def shift (c : Hole.Certificate p proc α) (h : s.ok .insert) :
    Summary (env (α:=α) .insert (s := s)) p (entry (env .insert) proc (before (s.side .insert))) s.mem :=
  ⟨true,after (s.side .insert),s.mem,c.cost,false,fun x => by
    have ok := (x.accept .insert).mpr h
    have run := c.shifts (Operation.trip ok)
    rw [Operation.enters,Operation.leaves,Operation.cost] at run
    dsimp only; rw [entry,start,arrived,acquired]; exact run,by intro no; contradiction⟩

theorem spare (x : Input α s) (ok : s.ok q) : (current x.val).len < (current x.val).cap :=
  Reserve.spare _ ((x.accept q).mpr ok).2

private theorem tail (x : Input α s) (ok : s.ok q) :
    DequeRead.wrapped ((current x.val).head+x.val.deq.len).toUInt64 (current x.val).cap.toUInt64 =
      (Operation.tailPos x.val).toUInt64 := by
  have yes := spare x ok
  rw [Reserve.same_len] at yes
  exact (Reserve.retained x.val.toRequest).valid.wrap _ (Nat.le_of_lt yes)

def worker [DecidableEq Instr] (p : Checked) (q : Operation) (s : Label) :
    Summarize (env (α:=α) q (s := s)) p := fun proc f m => do
  if h : s.full ∧ m = 0 ∧ f = initialGrow then
    let c ← Reserve.Grow.certify? p proc
    return h.2.1 ▸ h.2.2 ▸ grow c h.1
  if h : q = .insert ∧ s.ok .insert ∧ m = s.mem ∧ f = before (s.side .insert) then
    let c ← Hole.certify? p proc
    return h.1 ▸ h.2.2.1 ▸ h.2.2.2 ▸ shift c h.2.1
  if h : s.ok q then Wrap.worker (env := env q (s := s)) (.ref .sum) (.ref .cap) (.ref .tail) (fun x => tail x h) proc f m
  else none

end Insert

end Vive.Core.Reference.Library.WordDeque
