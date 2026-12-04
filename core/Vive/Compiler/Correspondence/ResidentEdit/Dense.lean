-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Frame

/-! A whole-buffer guard compares the index with the live length.
    A child guard compares it with the child extent. An accepted
    relative index adds to its first position without overflow. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference

abbrev Kind.dense (k : Kind) := k = .buffer ∨ k = .child

structure Dense (x : Input) : Prop where
  owner : x.owner.value = .buffer x.cap x.cells
  size : x.owner.kind = .buffer → x.owner.count = x.cells.size.toUInt64
  check : decide (x.index < x.owner.count) = x.read.isSome
  position : x.read.isSome = true → (x.number x.owner.kind.position).toNat = x.pos
  cell : ∀ v, x.read = some v → x.cells[x.pos]? = some v
  replace : ∀ v, x.owner.put x.index v = .buffer x.cap (x.cells.setIfInBounds x.pos v)

private theorem table (xs : Array Value) (i : UInt64) (fits : xs.size < UInt64.size) :
    decide (i < xs.size.toUInt64) = xs[i.toNat]?.isSome := by
  simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fits]
  by_cases h : i.toNat < xs.size
  · simp [h]
  · simp [h,Array.getElem?_eq_none (by omega : xs.size ≤ i.toNat)]

private theorem child (xs : Array Value) (first count i : UInt64) (bounds : first.toNat+count.toNat ≤ xs.size) :
    decide (i < count) = (if i < count then xs[first.toNat+i.toNat]? else none).isSome := by
  by_cases ok : i < count
  · have := UInt64.lt_iff_toNat_lt.mp ok
    have inside : first.toNat+i.toNat < xs.size := by omega
    simp [ok,inside]
  · simp [ok]

private theorem Input.dense (x : Input) (kind : x.owner.kind.dense) (valid : x.owner.Well) : Dense x := by
  obtain ⟨c,i,s,p,m⟩ := x
  cases c <;> try {simp [Container.kind,Kind.dense] at kind}
  case buffer cap xs =>
    refine ⟨rfl,fun _=>rfl,table xs i valid,?_,?_,?_⟩
    · intro _; change i.toNat = 0+i.toNat; simp
    · intro v seen; change xs[i.toNat]? = some v at seen; change xs[0+i.toNat]? = some v; simpa using seen
    · intro v; change Value.buffer cap (xs.setIfInBounds i.toNat v) = .buffer cap (xs.setIfInBounds (0+i.toNat) v); simp
  case child cap xs first count =>
    have guard_ := child xs first count i valid.2
    refine ⟨rfl,(by intro h; cases h),guard_,?_,?_,fun _=>rfl⟩
    · intro found
      have ok : i < count := of_decide_eq_true (guard_.trans found)
      have := UInt64.lt_iff_toNat_lt.mp ok
      change (first+i).toNat = first.toNat+i.toNat
      change xs.size < UInt64.size ∧ first.toNat+count.toNat ≤ xs.size at valid
      have fits : first.toNat+i.toNat < 2^64 := by change _ < 2^64 ∧ _ at valid; omega
      rw [UInt64.toNat_add,Nat.mod_eq_of_lt fits]
    · intro v h
      change (if i < count then xs[first.toNat+i.toNat]? else none) = some v at h
      split at h <;> first | exact h | contradiction

theorem Given.dense (u : Given b) (h : b.kind.dense) : Dense u.x := u.x.dense (u.kind.symm ▸ h) u.valid

end Vive.Compiler.Correspondence.ResidentEdit
