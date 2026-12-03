-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.StreamProof
import Vive.Core.Optimize.Elision.SpanGuard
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
    Incoming.length init s.view < UInt64.size ∧ s.divided b.toNat count (Incoming.length init s.view))

theorem Approved.endpoint (c : Approved p r) (member : span ∈ c.spans.toList)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (visited : j < count) :
    0 ≤ span.index b.toNat j ∧ span.index b.toNat j + span.width ≤ (Incoming.length init span.view : Int) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c.coverage _ member) with own | merged
  · obtain ⟨size,tests⟩ := gate.2 _ (of_decide_eq_true own) _ base
    have params := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c.literals).2 _ member
    have offset := of_decide_eq_true (Bool.and_eq_true_iff.mp params).2
    exact span.covers (span.division_guard offset size tests) visited
  · obtain ⟨w,used,verified⟩ := List.any_eq_true.mp merged
    exact w.fitted verified shape start control stop base (gate.1 _ used) counted visited

theorem Approved.access (c : Approved p r) (member : span ∈ c.spans.toList)
    (code : p.code[span.pc]?.bind Access.atInstr = some a)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (passed : Stream.Guarded c.guards init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (path : Stream.Path (Stream.frame c.requires) p policy (members r) r.header init j span.pc s) (index : readArg s a.index = .ok v) :
    j < count ∧ (v.toNat : Int) = span.index b.toNat j % 2^64 ∧ v.toNat + a.width ≤ extent s a.owner := by
  obtain ⟨width,visited,equal,addr⟩ := c.projection.address member code shape start passed control stop counted base path index
  have room := c.endpoint member shape start control stop base counted gate visited
  have actual := length_le init span.view
  refine ⟨visited,addr,?_⟩
  omega


/-- Without a separate span the renderer may omit the trip-count
    computation. The merged guard already requires a strict unit trip. -/
theorem Approved.distance (c : Approved p r) (member : s ∈ c.spans.toList)
    (merged : c.fit.separate.isEmpty) (x y : UInt64) :
    c.trip.count? x.toNat y.toNat = some (y.toNat - x.toNat) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c.coverage _ member) with own | compact
  · have hit := of_decide_eq_true own
    simp [Array.isEmpty] at merged
    simp [merged] at hit
  · obtain ⟨w,_,verified⟩ := List.any_eq_true.mp compact
    obtain ⟨post,phase,step_,rel,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp verified).1
    exact c.trip.unit_count post phase step_ rel x.toNat_lt y.toNat_lt

/-- The count may omit a last lap with a live scalar result. For a
    descending span the C pointer starts at the low end of that prefix. -/
def low (s : Span) (base count : Nat) := s.index base (if s.step < 0 then count-1 else 0)

private theorem chunk (s : Span) (unit : s.step.natAbs = width) (element : s.width = width)
    (a : 0 ≤ s.index base 0 ∧ s.index base 0 + s.width ≤ (size : Int))
    (b : 0 ≤ s.index base n ∧ s.index base n + s.width ≤ (size : Int)) :
    0 ≤ low s base (n+1) ∧ low s base (n+1) + ((n+1)*width : Nat) ≤ size := by
  by_cases down : s.step < 0
  · have move : s.step = -(width : Int) := by omega
    simp only [low,if_pos down,Nat.add_sub_cancel]
    simp only [Span.index,move,element,Int.neg_mul,Int.natCast_zero,Int.mul_zero,Nat.add_mul,Nat.one_mul,
      Int.natCast_add,Int.natCast_mul,Int.mul_comm (n:Int)] at *
    omega
  · have move : s.step = width := by omega
    simp only [low,if_neg down]
    simp only [Span.index,move,element,Int.natCast_zero,Int.mul_zero,Nat.add_mul,Nat.one_mul,
      Int.natCast_add,Int.natCast_mul,Int.mul_comm (n:Int)] at *
    omega

theorem Approved.bulk_bound (c : Approved p r) (chosen : c.bulk = some copy)
    (selected : copy.transfer = .copy span ∨ copy.destination = .view span)
    (shape : p.decl.slots.length ≤ init.size) (start : Entered p r.header (members r) policy init)
    (control : readArg init (.reg c.trip.counter) = .ok x) (stop : readArg init c.trip.limit = .ok z)
    (base : readArg init span.base = .ok b)
    (counted : c.trip.count? x.toNat z.toNat = some count) (gate : c.fit.passes init z.toNat count)
    (positive : 0 < copied) (within : copied ≤ count) :
    0 ≤ low span b.toNat copied ∧
      low span b.toNat copied + (copied * copy.destination.width : Nat) ≤ Incoming.length init span.view := by
  have checked := c.contiguous
  simp only [chosen,Option.all_some,Bulk.coveredBy,Bool.and_eq_true] at checked
  have covered : (span ∈ c.spans.toList ∧ span.step.natAbs = copy.destination.width) ∧
      span.width = copy.destination.width := by
    rcases selected with src | dst
    · simpa [src] using checked.2
    · simpa [dst] using checked.1
  cases copied with
  | zero => omega
  | succ n =>
    apply chunk span covered.1.2 covered.2
    all_goals exact c.endpoint covered.1.1 shape start control stop base counted gate (by omega)

end Vive.Core.Loops.Ordered
