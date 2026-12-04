-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCursor.Interval

/-! A history of peeks and reads at either end of a trial cursor.
    The final endpoints are determined by the successful consuming
    widths, and the original cursor can commit the whole trial. -/
namespace Vive.Core.Reference.Library.ByteCursor

structure Command where
  back : Bool
  move : Bool
  width : UInt64
namespace Command
def request (c : Command) (s : State) : Request := ⟨s,c.width⟩
def result (c : Command) (s : State) := (c.request s).piece c.back
def accepts (c : Command) (s : State) := (c.result s).isSome
def takes (c : Command) (s : State) := c.move && c.accepts s
def delta (back : Bool) (s : State) (c : Command) := if c.takes s && c.back == back then c.width.toNat else 0
def next (c : Command) (s : State) := {s with range := (c.request s).rest c.back (c.takes s)}
def packet (c : Command) (s : State) := s.call
  #[Bytes.view s.view,s.range.slot,word c.width,none] (c.accepts s)
  #[Bytes.view s.view,(c.next s).range.slot,word c.width,(c.result s).map Value.byteView]
theorem motion (c : Command) (s : State) (valid : s.valid) :
    Interval.Motion s.range (c.next s).range (delta false s c) (delta true s c) := by
  have ord := valid.2.1
  by_cases step : c.takes s
  · have live : (c.result s).isSome := (Bool.and_eq_true_iff.mp step).2
    have ok := (c.request s).valid_iff valid c.back
    have room : s.range.room c.width := (s.range.fits ord).mpr (ok.mp live)
    have travel := s.range.travel ord room c.back
    cases end_ : c.back <;> simpa [next,delta,step,end_,Request.rest,request] using travel
  · simpa [next,delta,step,Request.rest,request] using Interval.Motion.same ord
theorem valid (c : Command) (s : State) (v : s.valid) : (c.next s).valid := by
  have m := motion c s v
  refine ⟨v.1,m.ordered,?_⟩
  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp m.encloses.2) v.2.2
end Command

def final (s : State) : List Command → State
  | [] => s | h::t => final (h.next s) t
def consumed (back : Bool) (s : State) : List Command → Nat
  | [] => 0 | c::cs => Command.delta back s c + consumed back (c.next s) cs
theorem trajectory (s : State) (v : s.valid) (cmds : List Command) :
    (final s cmds).valid ∧ Interval.Motion s.range (final s cmds).range (consumed false s cmds) (consumed true s cmds) := by
  induction cmds generalizing s with
  | nil => exact ⟨v,.same v.2.1⟩
  | cons c cs ih =>
    obtain ⟨ok,motion⟩ := ih (c.next s) (c.valid s v)
    exact ⟨ok,(c.motion s v).trans motion⟩
theorem retained (s : State) (cmds : List Command) :
    (final s cmds).view=s.view ∧ (final s cmds).policy=s.policy ∧ (final s cmds).mem=s.mem := by
  induction cmds generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => exact ih (x.next s)
def publish (s : State) (part : Interval) := s.call (s.frame part.slot) true #[Bytes.view s.view,part.slot,none]
theorem can_commit (s : State) (v : s.valid) (cmds : List Command) :
    commit ⟨s,(final s cmds).range⟩ = publish s (final s cmds).range := by
  have yes := (trajectory s v cmds).2.encloses
  simp [commit,publish,yes]

end Vive.Core.Reference.Library.ByteCursor
