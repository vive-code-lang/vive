-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.StreamProof
import Vive.Core.Optimize.Loops.Ordered

namespace Vive.Core.Loops.Ordered
open Optimizer Optimizer.Elision Reference

def Window.passes (w : Window) (limit size : Nat) :=
  w.fixed ≤ size ∧ (w.rate = 0 ∨ limit ≤ (size - w.fixed) / w.rate)

private theorem Window.limit {w : Window} (gate : w.passes n size) : w.fixed + w.rate*n ≤ size := by
  rcases gate with ⟨first,zero|rate⟩
  · simp [zero,first]
  · by_cases z : w.rate = 0
    · simp [z,first]
    · have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mp rate
      rw [Nat.mul_comm] at this
      omega

theorem Window.fitted (w : Window) (verified : w.protects p r t span)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg t.counter) = .ok x) (stop : readArg init t.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (gate : w.passes z.toNat (Incoming.length init w.view))
    (counted : t.count? x.toNat z.toNat = some count) (inside : j < count) :
    0 ≤ span.index b.toNat j ∧ span.index b.toNat j + span.width ≤ (Incoming.length init span.view : Int) := by
  obtain ⟨eligible,entry⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨post,phase,step_,rel,view,scale,rate,offset⟩ := of_decide_eq_true eligible
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp entry
  have slack := proof.down.holds shape start (w.margin t span) (by simp)
  simp only [margin,Form.eval_plus,Form.eval_term,Form.eval_literal,values,operand base,operand stop,
    Range.seen control,Int.neg_mul,Int.sub_mul] at slack
  rw [t.unit_count post phase step_ rel x.toNat_lt z.toNat_lt] at counted
  have n := Option.some.inj counted
  have visit : (↑x.toNat : Int) + ↑j + 1 ≤ ↑z.toNat := by omega
  have end_ := Int.mul_le_mul_of_nonneg_left visit rate
  simp only [Int.mul_add,Int.mul_one] at end_
  have lower := Int.mul_nonneg scale (Int.ofNat_nonneg b.toNat)
  have grow := Int.mul_nonneg rate (Int.ofNat_nonneg j)
  have total := Int.ofNat_le.mpr (Window.limit gate)
  simp only [Int.natCast_add,Int.natCast_mul,view] at total
  unfold Span.index
  omega

/-- The same count and endpoints used by the renderer. A merged window
    tests a quotient, while separate spans test the actual first and last
    element. The original index may wrap outside the accepted interval. -/
def Preflight.passes (fit : Preflight) (init : Slots) (limit count : Nat) :=
  (∀ w ∈ fit.windows.toList, w.passes limit (Incoming.length init w.view)) ∧
  (∀ s ∈ fit.separate.toList, ∀ b, readArg init s.base = .ok b →
    s.fits b.toNat count (Incoming.length init s.view))

theorem Approved.access (c : Approved p r) (member : span ∈ c.spans.toList)
    (code : p.code[span.pc]?.bind Access.atInstr = some a)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (passed : Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Stream.Path p policy (members r) r.header init j span.pc s) (index : readArg s a.index = .ok v) :
    j < count ∧ (v.toNat : Int) = span.index b.toNat j % 2^64 ∧ v.toNat + a.width ≤ extent s a.owner := by
  obtain ⟨width,visited,equal,addr⟩ := c.projection.address member code shape start passed control stop counted base path index
  have room : 0 ≤ span.index b.toNat j ∧ span.index b.toNat j + span.width ≤ (Incoming.length init span.view : Int) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c.coverage _ member) with own | merged
    · exact span.covers (gate.2 _ (of_decide_eq_true own) _ base) visited
    · obtain ⟨w,used,verified⟩ := List.any_eq_true.mp merged
      exact w.fitted verified shape start control stop base (gate.1 _ used) counted visited
  have actual := length_le init span.view
  refine ⟨visited,addr,?_⟩
  omega

end Vive.Core.Loops.Ordered
