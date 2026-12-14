-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.ReverseLoop
import Vive.Core.Reference.Library.Adapter.Cases

namespace Vive.Core.Reference.Library.Rearrange

/-- All residents of an allocated vector, with a word-representable length. -/
structure Input where
  cap : Nat
  xs : List Value
  fits : xs.length < UInt64.size
  first : UInt64
  stop : UInt64
  mem : Memory
  policy : RunPolicy

def Input.range (x : Input) : Reverse.Range := ⟨x.cap,x.first,x.stop⟩

abbrev Input.valid (x : Input) := x.first.toNat ≤ x.stop.toNat ∧ x.stop.toNat ≤ x.xs.length

def reverse (x : Input) : Adapter.Call :=
  let i := x.first.toNat
  let j := x.stop.toNat
  ⟨x.range.args x.xs,x.mem,x.policy,j-i,decide x.valid,
    x.range.args (if x.valid then reversed x.xs i j else x.xs),x.mem⟩

namespace Reverse
open Machine

def Range.inspected (r : Range) (xs : List Value) := r.slots xs (word xs.length.toUInt64)

variable {r : Range} {xs : List Value}

private theorem measure :
    runOp policy (r.slots xs) m (.len 3 0) = .ok ⟨true,r.inspected xs,m⟩ := by
  have len : xs.toArray.size = xs.length := by simp
  conv => rhs; unfold Range.inspected; rw [← len]
  rfl

private theorem order :
    runOp policy (r.inspected xs) m (.cmp .le (.reg 1) (.reg 2)) =
      .ok ⟨decide (r.first.toNat ≤ r.stop.toNat),r.inspected xs,m⟩ := by
  rw [← cmp_le r.first.toNat_lt r.stop.toNat_lt]
  simp only [UInt64.ofNat_toNat]
  rfl

private theorem fits (bound : xs.length < UInt64.size) :
    runOp policy (r.inspected xs) m (.cmp .le (.reg 2) (.reg 3)) =
      .ok ⟨decide (r.stop.toNat ≤ xs.length),r.inspected xs,m⟩ := by
  rw [← cmp_le r.stop.toNat_lt bound]
  simp only [UInt64.ofNat_toNat]
  rfl

private theorem inspect (h : Certificate q) :
    exec p policy (n+2) (frame q (r.args xs)) [] m =
      run p policy q m n (if r.first.toNat ≤ r.stop.toNat then 2 else 13) (r.inspected xs) := by
  rw [frame,entry_vacant_locals h.vacant]
  change run p policy q m (n+2) 0 (r.slots xs) = _
  rw [step (h.site 0) measure,if_pos rfl,step (h.site 1) order]
  simp

private theorem empty :
    runOp policy (r.inspected xs) m (.cmp .eq (.reg 1) (.reg 2)) =
      .ok ⟨decide (r.first.toNat = r.stop.toNat),r.inspected xs,m⟩ := by
  have same : (r.first == r.stop) = decide (r.first.toNat = r.stop.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,UInt64.toNat_inj]
  rw [←same];rfl

private theorem enter (h : Certificate q) (nonempty : r.first.toNat < r.stop.toNat) :
    run p policy q m (n+3) 3 (r.inspected xs) = run p policy q m n 7 (r.state xs r.first.toNat (r.stop.toNat-1)) := by
  let u := r.slots xs (word xs.length.toUInt64) (word r.first)
  let v := r.slots xs (word xs.length.toUInt64) (word r.first) (word (r.stop - 1))
  have left : runOp policy (r.inspected xs) m (.set 4 (.reg 1)) = .ok ⟨true,u,m⟩ := rfl
  have right : runOp policy u m (.bin .sub 5 (.reg 2) (.lit 1)) = .ok ⟨true,v,m⟩ := rfl
  have last : r.stop - 1 = (r.stop.toNat - 1).toUInt64 := by
    calc
      _ = (r.stop.toNat-1+1).toUInt64 - 1 := by rw [Nat.sub_add_cancel (by omega)];simp
      _ = _ := by simp
  rw [step (h.site 3) empty,if_neg (by simpa using Nat.ne_of_lt nonempty),
      step (h.site 5) left,if_pos rfl,step (h.site 6) right,if_pos rfl]
  simp [Range.state,v,last]

theorem Certificate.accepts (h : Certificate q) (bound : xs.length < UInt64.size)
    (ordered : r.first.toNat ≤ r.stop.toNat) (inside : r.stop.toNat ≤ xs.length) :
    Returns p policy (cost (r.stop.toNat-r.first.toNat) + 5) (frame q (r.args xs))
      m true (r.args (reversed xs r.first.toNat r.stop.toNat)) m := by
  by_cases eq : r.first.toNat = r.stop.toNat
  · rw [show r.stop.toNat - r.first.toNat = 0 by omega]
    refine ⟨r.inspected xs,?_,?_⟩
    · change exec p policy 5 _ [] m = _
      rw [inspect h,if_pos ordered,step (h.site 2) (fits bound),if_pos (decide_eq_true inside),
          step (h.site 3) empty,if_pos (decide_eq_true eq),ret (h.site 4)]
    · rw [show reversed xs r.first.toNat r.stop.toNat = xs by simp [reversed,between,eq]]
      rfl
  rw [cost,if_neg (by omega)]
  let i := r.first.toNat
  let j := r.stop.toNat
  have len : (xs.take i).length = i := by simp only [List.length_take]; dsimp only [i]; omega
  have span : (between xs i j).length = j-i := width xs inside
  have stop : i + (j-i) = j := Nat.add_sub_of_le ordered
  have run_ := h.loop (p := p) (r := r) (policy := policy) (m := m) (xs.take i) (between xs i j) (xs.drop j)
    (by rw [len,span,stop]; exact r.stop.toNat_lt)
  rw [len,span,stop,divide xs (show i ≤ j from ordered)] at run_
  apply run_.before
  rw [inspect h,if_pos ordered,step (h.site 2) (fits bound),if_pos (decide_eq_true inside),enter h (by omega)]

theorem Certificate.rejects (h : Certificate q) (bound : xs.length < UInt64.size)
    (invalid : ¬ (r.first.toNat ≤ r.stop.toNat ∧ r.stop.toNat ≤ xs.length)) :
    Returns p policy (if r.first.toNat ≤ r.stop.toNat then 4 else 3) (frame q (r.args xs)) m false (r.args xs) m := by
  refine ⟨r.inspected xs,?_,rfl⟩
  by_cases ordered : r.first.toNat ≤ r.stop.toNat
  · rw [if_pos ordered,inspect h,if_pos ordered,step (h.site 2) (fits bound),if_neg (by simpa using (show ¬ r.stop.toNat ≤ xs.length by omega)),
       ret (h.site 13)]
  · rw [if_neg ordered,inspect h,if_neg ordered,ret (h.site 13)]

theorem Certificate.refuses (h : Certificate q) (bound : xs.length < UInt64.size)
    (invalid : ¬ (r.first.toNat ≤ r.stop.toNat ∧ r.stop.toNat ≤ xs.length)) :
    Returns p policy 4 (frame q (r.args xs)) m false (r.args xs) m := by
  exact (h.rejects bound invalid).extend (by split <;> omega)

theorem Certificate.executes (h : Certificate q) (x : Input) : (reverse x).runs p q (7+3*(x.stop.toNat-x.first.toNat)) := by
  unfold Adapter.Call.runs reverse
  by_cases valid : x.valid
  · simp only [decide_eq_true valid,if_pos valid]
    apply Returns.extend (h.accepts (r := x.range) x.fits valid.1 valid.2)
    dsimp only [Input.range]
    have := cost_bound (x.stop.toNat-x.first.toNat)
    omega
  · simp only [decide_eq_false valid,if_neg valid]
    exact (h.refuses (r := x.range) x.fits valid).extend (by omega)

/-- Each of the three calls in rotation reverses a contiguous block. -/
theorem Certificate.block (h : Certificate q) (pre mid post : List Value) (bound : (pre ++ mid ++ post).length < UInt64.size)
    (left : r.first.toNat = pre.length) (right : r.stop.toNat = pre.length + mid.length) :
    Returns p policy (cost mid.length + 5) (frame q (r.args (pre ++ mid ++ post)))
      m true (r.args (pre ++ mid.reverse ++ post)) m := by
  have use_ := h.accepts (p := p) (r := r) (m := m) (policy := policy) bound
    (by rw [left,right]; omega) (by rw [right]; simp)
  simpa only [left,right,Nat.add_sub_cancel_left,reversed_segment] using use_

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation reverse p q) := do
  let cert ← body? q code 3
  return ⟨⟨7,3⟩,Certificate.executes cert.down⟩

end Reverse
end Vive.Core.Reference.Library.Rearrange
