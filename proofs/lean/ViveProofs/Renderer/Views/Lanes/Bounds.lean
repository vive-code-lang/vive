-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Shape

/-! Every byte speculatively read in a full group lies inside the
    live descriptor. The equivalent scalar cursor advances without
    wrap, including when a rejected group resumes its original head. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}
theorem item (b : UInt8) : b ∈ bytes := by
  exact List.mem_map.mpr ⟨b.toNat,List.mem_range.mpr b.toNat_lt,by simp⟩

theorem works (ok : p.defined) (x : UInt8) : (p.trial x).isSome := ok.2 _ (item x)

abbrev Space (i limit len : UInt64) (k : Nat) := i.toNat+k ≤ limit.toNat ∧ i.toNat+k ≤ len.toNat
abbrev Guarded (i limit len : UInt64) (k : Nat) := 0 < k → Space i limit len k

theorem smaller (room : Space i end_ len n) (le : k ≤ n) : Space i end_ len k := by
  unfold Space at *
  omega

theorem bound (room : Space i end_ len n) (at_ : 0 < n) : i < end_ ∧ i < len := by
  unfold Space at *
  simp only [UInt64.lt_iff_toNat_lt]
  omega

def cursor (i : UInt64) (n : Nat) := i + n.toUInt64

theorem cursor_add (x : UInt64) (a b : Nat) : cursor x (a+b) = cursor (cursor x a) b := by
  simp [cursor,show (a+b).toUInt64 = a.toUInt64+b.toUInt64 from UInt64.ofNat_add a b,UInt64.add_assoc]

theorem index (room : Space i end_ len k) : (cursor i k).toNat = i.toNat + k := by
  have lt : i.toNat+k < 2^64 := Nat.lt_of_le_of_lt room.1 end_.toNat_lt
  unfold cursor
  simp [UInt64.toNat_add,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (show k < 2^64 by omega)]

theorem tail (room : Space i end_ len n) (le : k ≤ n) : Space (cursor i k) end_ len (n-k) := by
  unfold Space
  rw [index (smaller room le)]
  unfold Space at room
  omega

theorem distance (nz : 0 < n) (bound : n ≤ (difference i end_).toNat) : i.toNat+n ≤ end_.toNat := by
  unfold difference at bound
  split at bound
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)] at bound
    simp only [UInt64.lt_iff_toNat_lt] at h
    omega
  · change n ≤ 0 at bound
    omega

theorem window (r : Window) : Guarded i end_ len (r.count i end_ len).toNat := by
  unfold Window.count
  split <;> intro hp
  · have le (a b : UInt64) : (min a b).toNat ≤ a.toNat ∧ (min a b).toNat ≤ b.toNat := by
      change (if a ≤ b then a else b).toNat ≤ _ ∧ (if a ≤ b then a else b).toNat ≤ _
      by_cases ok : a ≤ b
      · simp only [if_pos ok]; exact ⟨Nat.le_refl _,UInt64.le_iff_toNat_le.mp ok⟩
      · simp only [if_neg ok]
        rw [UInt64.le_iff_toNat_le] at ok
        omega
    exact ⟨distance hp (le _ _).1,distance hp (le _ _).2⟩
  · cases hp

abbrev Readable (a : Descriptor) (heap : Heap) := ∀ x, x < a.len → (a.load? heap x).isSome

theorem samples_exist (valid : Readable a heap) (room : Space i end_ a.len n) :
    ∃ xs, samples a heap i n = some xs ∧ xs.length = n := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨b,load⟩ := Option.isSome_iff_exists.mp (valid i (bound room (by omega)).2)
    have next : Space (i+1) end_ a.len n := tail room (k:=1) (by omega)
    obtain ⟨xs,more,len⟩ := ih next
    exact ⟨b::xs,by simp [samples,load,more],by simp [len]⟩

theorem tested (ok : p.defined) (xs : List UInt8) : ∃ y, p.permit xs = some y ∧ (y ↔ ∀ x ∈ xs, p.trial x = some true) := by
  have all : ∃ flags, xs.mapM p.trial = some flags ∧ (flags.all id ↔ ∀ x ∈ xs, p.trial x = some true) := by
    induction xs with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons x xs ih =>
      obtain ⟨flag,hit⟩ := Option.isSome_iff_exists.mp (works ok x)
      obtain ⟨ys,tail_,rest⟩ := ih
      exact ⟨flag::ys,by rw [List.mapM_cons,hit]; simp [tail_],by simp [hit,rest]⟩
  obtain ⟨flags,find_,check⟩ := all
  exact ⟨_,by rw [Plan.permit,find_]; rfl,check⟩
end ViveProofs.Renderer.Views.Lanes
