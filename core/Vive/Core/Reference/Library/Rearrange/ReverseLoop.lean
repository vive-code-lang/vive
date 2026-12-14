-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.Segments
import Vive.Core.Reference.Library.Body

/-! At the loop head [i,j) remains to be reversed. One successful
iteration exchanges its outer residents and shrinks that interval by two. -/
namespace Vive.Core.Reference.Library.Rearrange.Reverse
open Machine

def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 2)) 2 13,
   .step (.cmp .le (.reg 2) (.reg 3)) 3 13,.step (.cmp .eq (.reg 1) (.reg 2)) 4 5,.ret true,
   .step (.set 4 (.reg 1)) 6 6,.step (.bin .sub 5 (.reg 2) (.lit 1)) 7 7,
   .step (.cmp .lt (.reg 4) (.reg 5)) 8 12,.step (.swap 0 (.reg 4) (.reg 5)) 9 13,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 10 10,.step (.bin .sub 5 (.reg 5) (.lit 1)) 11 11,
   .jump 7,.ret true,.ret false]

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

def loopCost (w : Nat) := 5 * (w/2) + 2

/-- A valid reversal uses exactly five instructions plus this work. -/
def cost (w : Nat) := if w = 0 then 0 else loopCost w + 1

theorem cost_bound (w : Nat) : cost w ≤ 3*w + 2 := by unfold cost loopCost; split <;> omega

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

private theorem stop (h : Certificate q) (le : j ≤ i) (fit : i < UInt64.size) :
    Returns p policy 2 ⟨q,7,r.state xs i j⟩ m true (r.args xs) m := by
  refine ⟨r.state xs i j,?_,rfl⟩
  change run p policy q m 2 7 _ = _
  rw [step (h.site 7) (compare fit (by omega)),if_neg (by simpa using Nat.not_lt.mpr le),ret (h.site 12)]

private theorem pair (h : Certificate q) (lt : i < j) (top : j < UInt64.size)
    (exchanged : IndexedBuffer.swap xs.toArray i j = some ys.toArray) (sizes : xs.length = ys.length) :
    run p policy q m (n+5) 7 (r.state xs i j) = run p policy q m n 7 (r.state ys (i+1) (j-1)) := by
  have down := dec (policy:=policy) (m:=m) (xs:=ys) (r:=r) (i:=i+1) (j:=j-1)
  rw [show j-1+1=j by omega] at down
  rw [step (h.site 7) (compare (by omega) top),if_pos (decide_eq_true lt),
      step (h.site 8) (swap (by omega) top exchanged sizes),if_pos rfl,
      step (h.site 9) inc,if_pos rfl,step (h.site 10) down,if_pos rfl,jump (h.site 11)]

/-- The loop tracks the last live index. Crossing the left endpoint
    terminates it even when the remaining interval has no center cell. -/
theorem Certificate.loop (h : Certificate q) (pre mid post : List Value) (top : pre.length + mid.length < UInt64.size) :
    Returns p policy (loopCost mid.length) ⟨q,7,r.state (pre ++ mid ++ post) pre.length (pre.length + mid.length - 1)⟩
      m true (r.args (pre ++ mid.reverse ++ post)) m := by
  cases mid with
  | nil => exact stop h (by simp) top
  | cons a tail =>
    cases last : tail.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp last
      subst tail
      rw [show loopCost [a].length = 2 by change loopCost 1 = 2;decide]
      exact stop (i:=pre.length) (j:=pre.length+1-1) (xs:=pre++[a]++post) h (by omega) (by omega)
    | some b =>
      obtain ⟨rest,rfl⟩ := List.getLast?_eq_some_iff.mp last
      let j := pre.length + (rest.length+1)
      have inBounds : j+1 < UInt64.size := by simpa [j,Nat.add_assoc] using top
      have child := Certificate.loop (p := p) (policy := policy) (m := m) h (pre++[b]) rest (a::post)
        (by simp only [List.length_append,List.length_singleton]; unfold j at inBounds; omega)
      have go := pair (p := p) (r := r) (policy := policy) (m := m) (n := loopCost rest.length) h (show pre.length < j by unfold j; omega)
        (by omega) (swap_ends pre rest post a b) (by simp)
      have boundary : pre.length+1+rest.length=j := by unfold j; omega
      simp only [List.length_append,List.length_singleton,boundary,List.append_assoc,List.singleton_append,
        List.cons_append] at child
      have count : loopCost (rest.length+1+1) = loopCost rest.length+5 := by unfold loopCost; omega
      simpa [j,count,← Nat.add_assoc] using child.before go
termination_by mid.length

end Vive.Core.Reference.Library.Rearrange.Reverse
