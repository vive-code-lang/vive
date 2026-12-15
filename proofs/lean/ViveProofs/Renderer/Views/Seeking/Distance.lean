-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Shape
import ViveProofs.Renderer.Views.Lanes.Bounds

/-! The bounded search terminates with the exact number of
    accepted bytes. A positive result peels its leading byte,
    leaving the same search with its cursor advanced once. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}

open Lanes (Guarded Readable)

theorem guarded : Guarded i end_ a.len (space i end_ a) := by unfold space Lanes.Guarded Lanes.Space; omega

theorem advanced (n : Nat) : Plan.advance p i end_ a (n+1) = i+(n+1).toUInt64 := by
  unfold Plan.advance
  split
  next eq =>
    obtain ⟨_,width⟩ := eq
    have fit := guarded (i:=i) (end_:=end_) (a:=a) (by omega)
    rw [←width] at fit
    have idx := Lanes.index fit
    unfold space at width
    unfold Lanes.cursor at idx
    apply UInt64.toNat_inj.mp
    split <;> rename_i order <;> rw [UInt64.le_iff_toNat_le] at order <;> omega
  next => rfl

theorem remaining (pos : 0 < space i end_ a) : space (i+1) end_ a + 1 = space i end_ a := by
  have h := end_.toNat_lt
  rw [space,UInt64.toNat_add,Nat.mod_eq_of_lt (by unfold space at pos; change i.toNat + 1 < _; omega)]
  unfold space at pos ⊢
  change min _ _ - (i.toNat + 1) + 1 = _
  omega

theorem works (ok : Query.defined q) (b : UInt8) : (Query.permit q key b).isSome := by
  cases q with
  | needle | repeated | masked _ _ => rfl
  | while_ e => exact ok.2 b (Lanes.item b)

theorem complete (ok : Query.defined q) (ready : Readable a heap) (bound : Guarded i end_ a.len count) :
    ∃ n, Query.scan q key a heap i count = some n ∧ n ≤ count := by
  induction count generalizing i with
  | zero => exact ⟨0,rfl,by omega⟩
  | succ n ih =>
    have span := bound (by omega)
    obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp (ready _ (Lanes.bound span (by omega)).2)
    obtain ⟨test_,got⟩ := Option.isSome_iff_exists.mp (works (key:=key) ok x)
    cases test_ with
    | false => exact ⟨_,by rw [Query.scan,read]; simp [got],Nat.zero_le _⟩
    | true =>
      have fit : Guarded (i+1) end_ a.len n := fun _ => Lanes.tail span (k:=1) (by omega)
      obtain ⟨amount,ran,le⟩ := ih fit
      exact ⟨amount+1,by rw [Query.scan,read]; simp [got,ran],by omega⟩

theorem peel (ok : Query.scan q key a heap i (space i end_ a) = some (n+1)) :
    ∃ b, a.load? heap i = some b ∧ q.permit key b = some true ∧
      q.scan key a heap (i+1) (space (i+1) end_ a) = some n := by
  cases count : space i end_ a with
  | zero => simp [count,Query.scan] at ok
  | succ cap =>
    have less := remaining (i:=i) (end_:=end_) (a:=a) (by omega)
    rw [count,Query.scan] at ok
    obtain ⟨x,read,yes⟩ := Option.bind_eq_some.mp ok
    obtain ⟨flag,pass,more⟩ := Option.bind_eq_some.mp yes
    cases flag
    · simp at more
    · obtain ⟨k,found,eq⟩ := Option.bind_eq_some.mp more
      cases Nat.succ.inj (Option.some.inj eq)
      refine ⟨x,read,pass,?_⟩
      rw [show space (i+1) end_ a = cap by omega]
      exact found

theorem last (ready : Readable a heap) (room : n+1 ≤ space i end_ a) :
    ∃ x, a.load? heap (i+n.toUInt64) = some x := by
  have range := guarded (i:=i) (a:=a) (end_:=end_) (by omega)
  have next := Lanes.tail range (k:=n) (by omega)
  exact Option.isSome_iff_exists.mp (ready _ (Lanes.bound next (by omega)).2)

end ViveProofs.Renderer.Views.Seeking
