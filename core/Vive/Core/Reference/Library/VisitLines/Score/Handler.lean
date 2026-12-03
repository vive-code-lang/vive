-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Score.Reader

/-! A selected callback returns the length times the
    incremented row counter for an accepted part, and
    refuses with its prior state on the first oversized
    part. Both branches retain the exact byte descriptor. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

variable {c : Config}

abbrev Path (c : Config) (p : Checked) (q : CheckedProc) (b : Bool) :=
  Adapter.Completion (env c (some b)) p (Adapter.entry (env c (some b)) q (input c)) 0 b (output c b) 0

private def path? (c : Config) (p : Checked) (q : CheckedProc) (b : Bool) : Option (Path c p q b) := do
  (← (reader p c (some b)).summarize? q (input c) 0).finish? b (output c b)

structure Handler (c : Config) (p : Checked) (q : CheckedProc) where
  yes : Path c p q true
  no : Path c p q false

def handler? (c : Config) (p : Checked) (q : CheckedProc) : Option (Handler c p q) := do
  return ⟨←path? c p q true,←path? c p q false⟩

def Handler.bound (s : Handler c p q) := max s.yes.cost.fixed s.no.cost.fixed
def update (c : Config) (b : Bool) (n : UInt64) := if b then n+c.step else n
def weight (c : Config) (n : UInt64) (part_ : ByteView) := count part_ * (n+c.step)
def value (c : Config) (b : Bool) (n : UInt64) (v : ByteView) := if b then some (weight c n v) else none
def reply (c : Config) (b : Bool) (limit rows : UInt64) (v : ByteView) :=
  Reply.returned (c.capture limit (update c b rows)) (value c b rows v)

private theorem begin_ (d : Sample b) : (env c b d).slots (input c) = args (c.capture d.val.limit d.val.rows) d.val.data := by
  unfold input capture Config.capture
  split <;> rfl

private theorem end_ (d : Sample b) (ok : Bool) :
    (env c b d).slots (output c ok) = published (c.capture d.val.limit (update c ok d.val.rows)) d.val.data
      (value c ok d.val.rows d.val.data) := by
  cases ok
  · exact begin_ d
  simp only [output,update,value,↓reduceIte,capture,Config.capture]
  split <;> rfl

private theorem returns (s : Path c p q b) (ok : fits limit v = b) (rows : UInt64) :
    Returns p policy s.cost.fixed (Machine.frame q (args (c.capture limit rows) v)) m b
      (published (c.capture limit (update c b rows)) v (value c b rows v)) m := by
  let t : Input := ⟨v,limit,rows,0,policy,m⟩
  let d : Sample (some b) := ⟨t,fun _ h => ok.trans (Option.some.inj h)⟩
  have ran := s.runs d
  rw [Adapter.entry,begin_,end_] at ran
  exact ran

theorem Handler.returns (s : Handler c p q) (rows : UInt64) (b : Bool) (ok : fits limit v = b) :
    Returns p policy s.bound (Machine.frame q (args (c.capture limit rows) v)) m b
      (published (c.capture limit (update c b rows)) v (value c b rows v)) m := by
  cases b
  · exact (Score.returns s.no ok rows).extend (Nat.le_max_right ..)
  · exact (Score.returns s.yes ok rows).extend (Nat.le_max_left ..)

theorem Handler.invoke (s : Handler c p q) (enough : s.bound ≤ fuel) :
    VisitLines.invoke p policy q fuel (c.capture limit rows) v m = .ok (reply c (fits limit v) limit rows v,m) := by
  let b := fits limit v
  have ok := (s.returns (policy := policy) (m := m) rows b rfl).extend enough
  have some_ : (value c b rows v).isSome = b := by cases b <;> rfl
  apply invoke_of_returns
  rw [some_]
  exact ok

end Vive.Core.Reference.Library.VisitLines.Score
