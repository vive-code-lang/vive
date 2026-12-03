-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Paint.State
import ViveProofs.Renderer.Views.Counted.State

/-! Evaluate each fallback statement on the projected slot array.
    The preflight guarantees every optional bounds and byte-size
    test in the original store. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

variable {j : Job} {vars : Vars} {s : Slots} {i : Nat} {x : UInt64} {m : Heap}
variable (h : Captures j vars s i) (r : Route)

private theorem both {get : C.Scalar.Lookup} (l : Renderer.Test get e true) (r : Renderer.Test get f true) :
    Renderer.Test get (.andAlso e f) true := by
  unfold Renderer.Test at *
  rw [C.Scalar.Expr.eval,l,r]
  rfl

include h in
theorem Captures.guard_ (lt : x.toNat < j.stop.toNat) :
    enabled (lookup vars (slot s i x)) (j.plan.guard_ r) = some true := by
  let get := lookup vars (slot s i x)
  have inside : x < j.target.len := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le lt h.room)
  have index := asWord (slotValue h.index h.live x)
  have len := asWord (sizeField (h.len x))
  have fits : Renderer.Test get j.plan.inView true := by
    simpa only [Plan.inView,extent,operand,decide_eq_true inside] using index.lt len
  have small : j.color ≤ 255 := UInt64.le_iff_toNat_le.mpr h.byte
  have narrow : Renderer.Test get (fitsByte j.plan.color) true := by
    simpa only [fitsByte,ByteAccess.Parsing.small,decide_eq_true small] using (asWord (h.color x)).bound
  unfold Plan.guard_
  cases r.span <;> cases r.width
  · rfl
  · exact condition narrow
  · exact condition fits
  · exact condition (both fits narrow)

include h in
theorem Captures.test (x : UInt64) :
    (r.row j.plan .test).block.eval vars (slot s i x) m =
      some (.running ⟨if x.toNat < j.stop.toNat then r.body else j.plan.exit,slot s i x,m⟩) := by
  have ok : C.Views.test (lookup vars (slot s i x)) j.plan.condition = some (decide (x < j.stop)) :=
    condition ((asWord (slotValue h.index h.live x)).lt (asWord (h.stop x)))
  simp [Route.row,Counted.Statement.block,Block.eval,ok,UInt64.lt_iff_toNat_lt]

include h in
theorem Captures.store (lt : x.toNat < j.stop.toNat) :
    (r.row j.plan .store).block.eval vars (slot s i x) m =
      (j.write m x).map (fun heap => .running ⟨r.increment,slot s i x,heap⟩) := by
  have enabled_ := h.guard_ r lt
  have idx := integer (slotValue h.index h.live x)
  have color := integer (h.color x)
  cases write : j.target.store? m x j.color.toUInt8 <;>
    simp [Job.write,Route.row,Counted.Statement.block,Block.eval,C.Views.access,Plan.transfer,enabled_,idx,color,h.dst,write]

include h in
theorem Captures.increment (x : UInt64) :
    (r.row j.plan .increment).block.eval vars (slot s i x) m = some (.running ⟨r.latch,slot s i (x+1),m⟩) := by
  have incr := integer (CountedLoop.increased (slotValue h.index h.live x))
  have size : i < (slot s i x).size := by simp [slot,h.live]
  have put := storeSlot (x:=x+1) h.index size
  rw [replace _ _ h.live] at put
  simp [Route.row,Counted.Statement.block,Block.eval,incr,put]

end ViveProofs.Renderer.Views.Paint
