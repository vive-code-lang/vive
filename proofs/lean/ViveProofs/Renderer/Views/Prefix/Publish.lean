-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Scratch
import ViveProofs.Renderer.Views.Relocate.Backing
import ViveProofs.Renderer.Views.Lanes.Bounds

/-! A complete vector reads its original bytes before any store.
    Every earlier replacement is disjoint from the unread suffix,
    because the fitted cursor advances without wrapping. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Relocate (Covered)
open Lanes (cursor Space)
variable {p : Plan} {a : Shape w p} {s : Slots} {d : Descriptor} {m : Heap} {i hi z : UInt64}

abbrev Future (d : Descriptor) (i : UInt64) (j : Nat) (before after_ : Heap) :=
  ∀ k, j ≤ k → k < 16 → d.load? after_ (cursor i k) = d.load? before (cursor i k)

private theorem later {u v : UInt64} (valid : Covered d q m) (idx : u.toNat < d.len.toNat)
    (next : u.toNat < v.toNat) :
    d.load? ((q.plus u.toNat).put m x) v = d.load? m v := by
  have ne : q.plus v.toNat ≠ q.plus u.toNat := by
    intro eq
    have off := congrArg Location.offset eq
    simp only [Location.plus] at off
    omega
  simp only [Descriptor.load?,valid.at_,Option.some_bind,resolves (valid.lives _ idx),if_neg ne]

private theorem zero (room : Space i hi d.len k) : ((cursor i k) == 0) = (i == 0 && k == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq]
  have eq := Lanes.index room
  constructor
  · intro h
    rw [h] at eq
    have lo : i.toNat = 0 ∧ k = 0 := by simp at eq; omega
    exact ⟨UInt64.toNat_inj.mp lo.1,lo.2⟩
  · rintro ⟨rfl,rfl⟩; rfl

abbrev Circuit (_a : Shape w p) (n : Nat) (s t : Slots) (m out : Heap) :=
    ScalarTrace w n ⟨p.fallback,s,m⟩ (.running ⟨p.fallback,t,out⟩)

private theorem visited (allow : p.eligible i z) (room : Space i hi d.len 16) (valid : Covered d q m)
    (h : At a s d hi i z) (fit : k ≤ 16) :
    ∃ t out, publish (p.lanes (sample d m i) i z) d m i k = some out ∧
      Covered d q out ∧ Future d i k m out ∧
      At a t d hi (cursor i k) (history p (sample d m i) i z k) ∧
      ExceptAt (marks a) t s ∧ Circuit a (p.elapsed w i k) s t m out := by
  induction k with
  | zero =>
    exact ⟨s,m,rfl,valid,fun _ _ _ => rfl,by simpa [cursor,history] using h,.refl,.done⟩
  | succ k ih =>
    have lt : k < 16 := by omega
    obtain ⟨t,out,run_,back,stable,now,ed,pass⟩ := ih (by omega)
    obtain ⟨go,small⟩ := Lanes.bound (Lanes.tail room (Nat.le_of_lt lt)) (by omega)
    have inside := UInt64.lt_iff_toNat_lt.mp small
    obtain ⟨x,read⟩ := back.load inside
    have val : sample d m i k = x.toUInt64 := by
      change ((d.load? m (cursor i k)).getD 0).toUInt64 = x.toUInt64
      rw [← stable k (Nat.le_refl k) lt,read]; rfl
    have state : history p (sample d m i) i z (k+1) =
        update p (cursor i k == 0) (history p (sample d m i) i z k) x.toUInt64 := by
      rw [history,val,zero (Lanes.smaller room (Nat.le_of_lt lt))]
    let y := (p.lanes (sample d m i) i z k).toUInt8
    have output : y = (update p (cursor i k == 0) (history p (sample d m i) i z k) x.toUInt64).toUInt8 := by
      simp only [y,result a.net _ _ _ allow _ lt,state]
    let store := back.store inside y
    have replay := now.lap x go small read (show d.store? _ _ _ = some ((q.plus (cursor i k).toNat).put out y) by rw [← output]; exact store)
    refine ⟨advance a t (cursor i k) (history p (sample d m i) i z k) x,_,?_,back.after inside y,?_,?_,(writes ..).trans ed,?_⟩
    · simp only [publish,run_,bind,Option.bind]; exact store
    · intro j next last
      have order : (cursor i k).toNat < (cursor i j).toNat := by
        rw [Lanes.index (Lanes.smaller room (Nat.le_of_lt lt)),Lanes.index (Lanes.smaller room (Nat.le_of_lt last))]
        omega
      rw [later back inside order,stable j (by omega) last]
    · rw [state,Lanes.cursor_add]
      exact now.step x
    · rw [Plan.elapsed_next,Nat.add_comm]
      exact pass.then_ replay

theorem tile (allow : p.eligible i z) (room : Space i hi d.len 16) (valid : Covered d q m) (h : At a s d hi i z) :
    ∃ t out, let xs := p.lanes (sample d m i) i z
      publish xs d m i 16 = some out ∧ Covered d q out ∧
      (At a t d hi (i+16) (p.vector.carry xs 0) ∧ p.eligible (i+16) (p.vector.carry xs 0)) ∧
      ExceptAt (marks a) t s ∧ Circuit a (p.elapsed w i 16) s t m out := by
  obtain ⟨t,out,done,mem,_,state,writes_,trace⟩ := visited allow room valid h (Nat.le_refl 16)
  refine ⟨t,out,done,mem,?_,writes_,trace⟩
  let xs := p.lanes (sample d m i) i z
  have last : p.vector.carry xs 0 = xs 15 := by
    have eq := carried a.net.2.2.1 xs ⟨0,by rw [a.net.2.1]; decide⟩
    simpa only [a.net.2.1] using eq
  rw [last]; unfold xs; rw [result a.net _ _ _ allow _ (show 15 < 16 by decide)]
  exact ⟨state,continues _ _ _⟩

end ViveProofs.Renderer.Views.Prefix
