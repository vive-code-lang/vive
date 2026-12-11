-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Loop

/-! The result of one allocation request fixes the complete
    public return. Success constructs a dense buffer with exact
    length, capacity and contents. The specialized word assignment
    requires a word seed. -/
namespace Vive.Core.Reference.Library.BufferRepeat
variable {n : UInt64} {v : Value} {dst : Option Value} {m : Memory} {policy : RunPolicy} {p : Checked}

def cost (ok : Bool) (n : UInt64) := if ok then if n = 0 then 3 else 6*rounds n.toNat 1+7 else 2

def result (dst : Option Value) (ok : Bool) (n : UInt64) (v : Value) := if ok then some (full n v) else dst

theorem cost_bound (ok : Bool) (n : UInt64) : cost ok n ≤ 391 := by
  have := rounds_bound n
  unfold cost
  split <;> (try split) <;> omega

private theorem enough (h : n ≠ 0) : 0 < n.toNat := by
  have diff : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  omega

theorem Worker.started (w : Worker q wordCopy) (fit : Seed wordCopy v) (positive : n ≠ 0) :
    run p policy q m (fuel+3) 1 (active n v 0 {}) = run p policy q m fuel 4 (active n v 1 {}) := by
  rw [Library.step (w.site 1) zero]
  simp only [beq_iff_eq,positive,↓reduceIte]
  rw [succeeds (w.site 2) (seed fit),succeeds (w.site 3) (place (enough positive))]

theorem Worker.exec (w : Worker q wordCopy) (fit : Seed wordCopy v)
    (req : Reference.request policy m n.toNat = (ok,after)) :
    ∃ r, Machine.exec p policy (cost ok n) (Machine.frame q (args dst n v)) [] m =
      .ok (.returned ok (slots (result dst ok n v) n v none r),after) := by
  change ∃ r, run p policy q m _ 0 (entrySlots q (args dst n v)) = _
  rw [w.entry]
  cases ok with
  | false =>
    refine ⟨{},?_⟩
    change run _ _ _ _ 2 _ _ = _
    rw [Library.step (w.site 0) (allocate req)]
    simp only [Bool.false_eq_true,↓reduceIte]
    exact Library.ret (w.site 12)
  | true =>
    by_cases empty : n = 0
    · subst n
      refine ⟨{},?_⟩
      change run _ _ _ _ 3 _ _ = _
      rw [succeeds (w.site 0) (allocate req)]
      simp only [↓reduceIte]
      rw [Library.step (w.site 1) zero]
      exact Library.ret (w.site 10)
    · have pos := enough empty
      obtain ⟨r,ran⟩ := w.loop (v:=v) (r:={}) (policy:=policy) (p:=p) (m:=after) (k:=1) (by decide) pos
      refine ⟨r,?_⟩
      simp only [cost,empty,↓reduceIte]
      rw [succeeds (w.site 0) (allocate req)]
      simp only [↓reduceIte]
      rw [w.started fit empty]
      exact ran

theorem Worker.returns (w : Worker q wordCopy) (fit : Seed wordCopy v)
    (req : Reference.request policy m n.toNat = (ok,after)) :
    Returns p policy (cost ok n) (Machine.frame q (args dst n v)) m ok (args (result dst ok n v) n v) after := by
  obtain ⟨r,ran⟩ := w.exec fit req
  exact ⟨_,ran,local_args⟩

theorem Worker.bounded (w : Worker q wordCopy) (fit : Seed wordCopy v) :
    let reply := Reference.request policy m n.toNat
    Returns p policy 391 (Machine.frame q (args dst n v)) m reply.1 (args (result dst reply.1 n v) n v) reply.2 :=
  (w.returns fit rfl).extend (cost_bound ..)

end Vive.Core.Reference.Library.BufferRepeat
