-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.Segments
import Vive.Core.Reference.Library.Body

/-! At the loop head [i,j) remains to be reversed. One successful
iteration exchanges its outer residents and shrinks that interval by two. -/
namespace Vive.Core.Reference.Library.Rearrange.Reverse
open Machine

def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 2)) 2 12,
   .step (.cmp .le (.reg 2) (.reg 3)) 3 12,.step (.set 4 (.reg 1)) 4 4,.step (.set 5 (.reg 2)) 5 5,
   .step (.cmp .lt (.reg 4) (.reg 5)) 6 11,.step (.bin .sub 5 (.reg 5) (.lit 1)) 7 7,
   .step (.cmp .lt (.reg 4) (.reg 5)) 8 11,.step (.swap 0 (.reg 4) (.reg 5)) 9 12,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 10 10,.jump 5,.ret true,.ret false]

abbrev Certificate (q : CheckedProc) := Body q code 3

structure Range where
  cap : Nat
  first : UInt64
  stop : UInt64

def Range.args (r : Range) (xs : List Value) : Slots :=
  #[some (.buffer r.cap xs.toArray),word r.first,word r.stop]

def Range.slots (r : Range) (xs : List Value) (n i j : Option Value := none) : Slots :=
  #[some (.buffer r.cap xs.toArray),word r.first,word r.stop,n,i,j]

def Range.state (r : Range) (xs : List Value) (i j : Nat) :=
  r.slots xs (word xs.length.toUInt64) (word i.toUInt64) (word j.toUInt64)

def cost (w : Nat) := 6 * (w/2) + 2 * (w%2) + 2

theorem cost_bound (w : Nat) : cost w ≤ 3*w + 2 := by unfold cost; omega

variable {r : Range} {xs : List Value} {i j : Nat}

private theorem compare (hi : i < UInt64.size) (hj : j < UInt64.size) :
    runOp policy (r.state xs i j) m (.cmp .lt (.reg 4) (.reg 5)) =
      .ok ⟨decide (i < j),r.state xs i j,m⟩ := by
  rw [← cmp_lt hi hj]
  rfl

private theorem dec :
    runOp policy (r.state xs i (j+1)) m (.bin .sub 5 (.reg 5) (.lit 1)) =
      .ok ⟨true,r.state xs i j,m⟩ := by
  have val : (j+1).toUInt64 - 1 = j.toUInt64 := by simp
  conv => rhs; unfold Range.state; rw [← val]
  rfl

private theorem inc :
    runOp policy (r.state xs i j) m (.bin .add 4 (.reg 4) (.lit 1)) =
      .ok ⟨true,r.state xs (i+1) j,m⟩ := by
  have val : i.toUInt64 + 1 = (i+1).toUInt64 := by simp
  conv => rhs; unfold Range.state; rw [← val]
  rfl

private theorem swap (hi : i < UInt64.size) (hj : j < UInt64.size)
    (exchanged : IndexedBuffer.swap xs.toArray i j = some ys.toArray) (sizes : xs.length = ys.length) :
    runOp policy (r.state xs i j) m (.swap 0 (.reg 4) (.reg 5)) = .ok ⟨true,r.state ys i j,m⟩ := by
  let s := r.state xs i j
  have read : readBuffer s 0 = .ok (r.cap,xs.toArray) := rfl
  have left : readArg s (.reg 4) = .ok i.toUInt64 := rfl
  have right : readArg s (.reg 5) = .ok j.toUInt64 := rfl
  change runOp policy s m _ = _
  simp only [runOp,read,left,right,bind,Except.bind,UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hj,exchanged]
  conv => rhs; unfold Range.state; rw [← sizes]
  rfl

private theorem start (h : Certificate q) (less : i < j+1) (top : j+1 < UInt64.size) :
    run p policy q m (n+3) 5 (r.state xs i (j+1)) = run p policy q m n (if i < j then 8 else 11) (r.state xs i j) := by
  rw [step (h.site 5) (compare (by omega) top),if_pos (decide_eq_true less),
      step (h.site 6) dec,if_pos rfl,step (h.site 7) (compare (by omega) (by omega))]
  simp

private theorem pair (h : Certificate q) (lt : i < j) (top : j+1 < UInt64.size)
    (exchanged : IndexedBuffer.swap xs.toArray i j = some ys.toArray) (sizes : xs.length = ys.length) :
    run p policy q m (n+6) 5 (r.state xs i (j+1)) = run p policy q m n 5 (r.state ys (i+1) j) := by
  rw [start h (by omega) top,if_pos lt,step (h.site 8) (swap (by omega) (by omega) exchanged sizes),if_pos rfl,
      step (h.site 9) inc,if_pos rfl,jump (h.site 10)]

/-- Execute the loop for an arbitrary initial range. The returned vector
contains the reversed middle and the exact surrounding values. -/
theorem Certificate.loop (h : Certificate q) (pre mid post : List Value) (top : pre.length + mid.length < UInt64.size) :
    Returns p policy (cost mid.length) ⟨q,5,r.state (pre ++ mid ++ post) pre.length (pre.length + mid.length)⟩
      m true (r.args (pre ++ mid.reverse ++ post)) m := by
  cases mid with
  | nil =>
    let s := r.state (pre ++ [] ++ post) pre.length pre.length
    have fits : pre.length < UInt64.size := top
    have done : run p policy q m 2 5 s = .ok (.returned true s,m) := by
      rw [show s = _ from rfl,step (h.site 5) (compare fits fits),if_neg (by simp),ret (h.site 11)]
    exact ⟨s,done,rfl⟩
  | cons a tail =>
    cases last : tail.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp last
      subst tail
      let xs := pre ++ [a] ++ post
      let s := r.state xs pre.length pre.length
      have done : run p policy q m 4 5 (r.state xs pre.length (pre.length+1)) = .ok (.returned true s,m) := by
        rw [start h (by omega) top,if_neg (by omega),ret (h.site 11)]
      rw [show cost [a].length = 4 by change cost 1 = 4; decide]
      exact ⟨s,done,rfl⟩
    | some b =>
      obtain ⟨rest,rfl⟩ := List.getLast?_eq_some_iff.mp last
      let j := pre.length + (rest.length+1)
      have inBounds : j+1 < UInt64.size := by simpa [j,Nat.add_assoc] using top
      have child := Certificate.loop (p := p) (policy := policy) (m := m) h (pre++[b]) rest (a::post)
        (by simp only [List.length_append,List.length_singleton]; unfold j at inBounds; omega)
      have go := pair (p := p) (r := r) (policy := policy) (m := m) (n := cost rest.length) h (show pre.length < j by unfold j; omega)
        inBounds (swap_ends pre rest post a b) (by simp)
      have boundary : pre.length+1+rest.length=j := by unfold j; omega
      simp only [List.length_append,List.length_singleton,boundary,List.append_assoc,List.singleton_append,
        List.cons_append] at child
      have count : cost (rest.length+1+1) = cost rest.length+6 := by unfold cost; omega
      simpa [j,count,← Nat.add_assoc] using child.before go
termination_by mid.length

end Vive.Core.Reference.Library.Rearrange.Reverse
