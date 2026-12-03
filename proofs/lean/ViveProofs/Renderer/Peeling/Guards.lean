-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Read

/-! Execution of the tests and increment in the actual selected
    blocks. On an active peeled lap the distance is positive, so
    incrementing the unsigned index stays inside its carrier. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {a : Address} {s : Store} {c : Trip}

theorem direct (v : TripValue c a s i n) :
    (c.check yes no).exec a s ops = some ⟨if i < n then yes else no,s⟩ := by
  simp only [Trip.check,Fragment.exec,executeWith,List.foldr_cons,List.foldr_nil,Action.exec,test v]
  by_cases h : i < n <;> simp [truth,h,State.enter]

theorem outer (v : TripValue c a s i n) :
    (c.gate normal short done).exec a s ops =
      some ⟨if i < n then (if n-i > 2 then normal else short) else done,s⟩ := by
  simp only [Trip.gate,Fragment.exec,executeWith,List.foldr_cons,List.foldr_nil,Action.exec,Expr.eval,test v]
  by_cases h : i < n
  · rw [difference v (by omega)]
    by_cases many : n-i > 2 <;> simp [truth,h,many,State.enter,unary]
  · simp [truth,h,State.enter,unary]

theorem unavailable (missing : c.test.eval (scope s a) ops = none) :
    (c.gate n x d).exec a s ops = none ∧ (c.check y z).exec a s ops = none := by
  simp [Trip.gate,Trip.check,Fragment.exec,executeWith,Action.exec,Expr.eval,missing]

theorem jump (label : String) : (goto_ label).exec a s ops = some ⟨label,s⟩ := rfl

private theorem plus (read_ : Reads a s c.index i) (fits : i + 1 < 2^64) :
    (Expr.binary .add (operand c.index) (.literal .u64 1)).eval (scope s a) ops = some ⟨.u64,i+1⟩ := by
  have low := read_.range.1
  have fit := exact_word (n := i+1) (by omega) fits
  obtain ⟨x,hx,rfl⟩ := read_.eval (ops := ops)
  simp only [Expr.eval,hx]
  change some (Number.mk .u64 (word (word x + 1))) = _
  rw [fit]

private theorem next (left : Reads a s c.index i) (fit : i+1 < 2^64)
    (ran : (c.bump dst).exec a s ops = some out) :
    out = ⟨dst,put s (a c.index) ⟨.u64,some (i+1),true⟩⟩ := by
  have ok := plus (ops := ops) left fit
  have bound : CType.u64.convert (i+1) = i+1 := exact_word (by have := left.range; omega) fit
  obtain ⟨x,wr,hit,_⟩ := left
  simp only [Trip.bump,Fragment.exec,executeWith,List.foldr_cons,List.foldr_nil,Action.exec,ok] at ran
  cases wr <;> simp [State.write,State.enter,State.lookup,hit,guard,bound] at ran
  · cases ran
  · exact ran.symm

theorem bumped (band : Holds b a s) (low : 1 ≤ b.low) (diff : a b.counter.index ≠ a b.counter.limit)
    (ran : (b.counter.bump dst).exec a s ops = some out) : out.label = dst ∧ Holds b.next a out.store := by
  obtain ⟨i,n,⟨left,right⟩,lo,hi⟩ := band
  have fits : i+1 < 2^64 := by have := right.range; omega
  rw [next left fits ran]
  refine ⟨rfl,i+1,n,⟨?_,?_⟩,by dsimp [Band.next]; omega,by dsimp [Band.next]; omega⟩
  · exact ⟨i+1,true,by simp [Band.next,put],exact_word (by have := left.range; omega) fits⟩
  · simpa [Reads,put,Band.next,diff] using right

end ViveProofs.Renderer.Peeling
