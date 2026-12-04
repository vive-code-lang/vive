-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Fields
import ViveProofs.Renderer.Views.Lanes.Bounds

/-! For any positive count both shifted windows have enough
    space for the entire prefix. Every computed address and
    the final cursor agree with nonwrapping natural arithmetic. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy

variable {a : Span} {j : Job} {x : UInt64}

abbrev Space (a : Span) (i : UInt64) (k : Nat) := a.offset.toNat + i.toNat + k ≤ a.data.len.toNat

structure Room (j : Job) (k : Nat) : Prop where
  stop : j.first.toNat+k ≤ j.limit.toNat
  areas : ∀ d : Bool, Space (j.side d) j.first k

theorem space (positive : 0 < n) (le : n ≤ (a.available x).toNat) : Space a x n := by
  have fits := Lanes.distance positive (show n ≤ (C.Views.Lanes.difference x a.capacity).toNat from le)
  have enough := Lanes.distance (n:=x.toNat+n) (by omega) fits
  unfold Space
  omega

private theorem minimum (a b : UInt64) : (min a b).toNat ≤ a.toNat ∧ (min a b).toNat ≤ b.toNat := by
  change (if a ≤ b then a else b).toNat ≤ _ ∧ (if a ≤ b then a else b).toNat ≤ _
  split <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega

theorem room (pos : j.count > 1) : Room j j.count.toNat := by
  have n : 0 < j.count.toNat := Nat.lt_trans (by decide) (UInt64.lt_iff_toNat_lt.mp pos)
  let limit := C.Views.Lanes.difference j.first j.limit
  let left := j.src.available j.first
  let right := j.dst.available j.first
  obtain ⟨before_,after_⟩ := minimum (min limit left) right
  obtain ⟨l,r⟩ := minimum limit left
  refine ⟨Lanes.distance n (Nat.le_trans before_ l),?_⟩
  intro d
  cases d
  · exact space n (Nat.le_trans before_ r)
  · exact space n after_

theorem Room.first (a : Room j n) (limit : k ≤ n) : (j.index k).toNat = j.first.toNat+k := by
  have fit : Lanes.Space j.first j.limit j.limit n := ⟨a.stop,a.stop⟩
  exact Lanes.index (Lanes.smaller fit limit)

theorem Room.addr (a : Room j n) (limit : k ≤ n) (d : Bool) :
    ((j.side d).pos (j.index k)).toNat = (j.side d).offset.toNat+j.first.toNat+k := by
  have bound := a.areas d
  have len := (j.side d).data.len.toNat_lt
  unfold Space at bound
  rw [Span.pos,UInt64.toNat_add,a.first limit,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Room.fits (a : Room j n) (pos : k < n) (d : Bool) : ((j.side d).pos (j.index k)).toNat < (j.side d).data.len.toNat := by
  rw [a.addr (by omega) d]
  have := a.areas d
  unfold Space at this
  omega

theorem Room.test (a : Room j n) (pos : k < n) : j.index k < j.limit := by
  rw [UInt64.lt_iff_toNat_lt,a.first (by omega)]
  have := a.stop
  omega

@[simp] theorem zero (j : Job) : j.index 0 = j.first := by simp [Job.index]
@[simp] theorem next (j : Job) (k : Nat) : j.index (k+1) = j.index k+1 := Lanes.cursor_add _ _ _

end ViveProofs.Renderer.Views.SpanCopy
