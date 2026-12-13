-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Insert.Model

/-! Construct the exact shift_hole request from the chosen endpoint
    and the target index. Endpoint pushes start at their destination. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Insert
open Adapter

namespace Operation
variable {q : Operation} {r : Offer α}

def start (q : Operation) (r : Offer α) := (current r).holeIndex (q.side r)
def tailPos (r : Offer α) := (current r).pos r.deq.len
def firstPos (q : Operation) (r : Offer α) := if q.side r = .front then (current r).prior else tailPos r
def stride (q : Operation) (r : Offer α) := if q.side r = .front then 1 else (current r).cap-1
def hole (q : Operation) (r : Offer α) := (q.basis r).hole (q.index r)

theorem location (q : Operation) (r : Offer α) :
    (q.basis r).pos (q.start r) = q.firstPos r := by
  have valid := (Reserve.retained r.toRequest).valid
  unfold basis start firstPos
  cases q.side r
  · exact valid.backward.pos_zero
  · change (current r).pos (current r).len = tailPos r
    rw [Reserve.same_len]; rfl

theorem initial (ok : q.accepted r) : ((q.basis r).hole (q.start r)).storage = (current r).image.storage :=
  (Reserve.retained r.toRequest).valid.expand_storage (Reserve.spare r.toRequest ok.2) _

theorem target (ok : q.accepted r) : q.index r ≤ (q.basis r).len := by rw [length]; exact ok.1

private theorem ordered (ok : q.accepted r) :
    if decide (q.side r = .front) then q.start r ≤ q.index r else q.index r ≤ q.start r := by
  unfold start
  cases q.side r
  · exact Nat.zero_le _
  · change q.index r ≤ (current r).len; rw [Reserve.same_len]; exact ok.1

def trip (ok : q.accepted r) : Hole.Trip α where
  r := {r.toRequest with deq := q.basis r,valid := q.validated r,mem := (Reserve.room r.toRequest).mem}
  spare := q.room ok
  first := q.start r
  stop := q.index r
  src := by
    change q.start r ≤ (q.basis r).len
    rw [basis,Ring.expand_len]
    exact Ring.hole_le ..
  dst := target ok
  forward := decide (q.side r = .front)
  ordered := ordered ok

theorem stride_trip (ok : q.accepted r) : (trip ok).stride = q.stride r := by
  change (if decide (q.side r = .front) then 1 else (q.basis r).cap-1) = _
  simp [stride,basis]
theorem cost (ok : q.accepted r) : (trip ok).count = q.units r := by
  change (if decide (q.side r = .front) then q.index r-q.start r else q.start r-q.index r) = _
  unfold units start
  cases q.side r
  · rfl
  · simp [Ring.holeIndex,Reserve.same_len,remaining]

def before (q : Operation) (r : Offer α) :=
  #[some (current r).image.storage,Library.word (q.firstPos r).toUInt64,Library.word (q.stride r).toUInt64,
    Library.word (q.units r).toUInt64,Library.word (current r).cap.toUInt64]
def after (q : Operation) (r : Offer α) :=
  #[some (q.hole r).storage,Library.word (q.offset r).toUInt64,Library.word (q.stride r).toUInt64,
    Library.word 0,Library.word (current r).cap.toUInt64]

theorem enters (ok : q.accepted r) : (trip ok).args = q.before r := by
  simp only [Hole.Trip.args,Hole.Trip.frame,stride_trip,cost]
  change #[some ((q.basis r).hole (q.start r)).storage,Library.word ((q.basis r).pos (q.start r)).toUInt64,
    Library.word (q.stride r).toUInt64,Library.word (q.units r).toUInt64,Library.word (q.basis r).cap.toUInt64] = _
  rw [initial ok,location,basis,Ring.expand_cap]; rfl

theorem leaves (ok : q.accepted r) : (trip ok).output = q.after r := by
  simp only [Hole.Trip.output,Hole.Trip.frame,stride_trip]
  change #[some (q.hole r).storage,Library.word (q.offset r).toUInt64,Library.word (q.stride r).toUInt64,
    Library.word 0,Library.word (q.basis r).cap.toUInt64] = _
  rw [basis,Ring.expand_cap]; rfl

theorem push_start (s : Side) (r : Offer α) : (push s).start r = (push s).index r := by
  cases s
  · rfl
  · exact Reserve.same_len r.toRequest
theorem push_offset (s : Side) (r : Offer α) : (push s).offset r = (push s).firstPos r := by
  rw [offset,←push_start,location]
theorem push_image (ok : (push s).accepted r) : ((push s).hole r).storage = (current r).image.storage := by
  unfold hole; rw [←push_start,initial ok]

theorem output_head (q : Operation) (r : Offer α) :
    (q.output r).head = if q.side r = .front then (current r).prior else (current r).head := by
  unfold output basis
  cases q.side r <;> rfl
end Operation

end Insert

end Vive.Core.Reference.Library.WordDeque
