-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Preparation
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.ByteWindows

namespace Vive.Core.Reference
open Interleaving (covers)
open ByteView (extent)

namespace ByteOrigin

/-- Every byte view in the child slot lies inside the parent at the same element width. -/
def Descends (parent child : Option Value) (width := 1) : Prop :=
  ∀ c, child = some (.byteView c) → ∃ p, parent = some (.byteView p) ∧
    Within (p.extent width) (c.extent width)

theorem Descends.trans (a : Descends x y n) (b : Descends y z n) : Descends x z n := by
  intro c hc
  obtain ⟨p,hp,child⟩ := b c hc
  obtain ⟨v,hv,parent⟩ := a p hp
  exact ⟨v,hv,parent.then child⟩

theorem Descends.installed {src dst : Nat} {before after : Slots} (read : before[src]! = some (.byteView v))
    (write : after = before.set! dst (some (.byteView child))) (inside : Within (v.extent width) (child.extent width)) :
    Descends before[src]! after[dst]! width := by
  intro w seen
  rw [write] at seen
  have := Value.byteView.inj (Option.some.inj (Slots.written seen))
  subst w
  exact ⟨v,read,inside⟩

theorem Descends.narrowed {i parent : Nat} (prep : prepareCall s xs ws = .ok (some (actual,parents)))
    (arg : xs[i]? = some parent) (units : ∀ w ∈ ws, w.position = i → w.stride = n) : Descends s[parent]! actual[i]! n := by
  intro child live
  have at_ : actual[i]? = some (some (.byteView child)) := by
    cases found : actual[i]? <;> simp [CallInventory.value_eq_join,found] at live
    simp [live]
  exact prepare_byte_view prep arg at_ (fun w hit at_ => Nat.le_of_eq (units w hit at_))

end ByteOrigin

/-- A formal receives either the original descriptor or a cut of it. -/
def Portion (s : Slots) (parent child : ByteView) : Option CallWindow → Prop
  | none => child = parent
  | some win => WindowSlice s win parent child

/-- The same storage and starting address, with a possibly shorter length. -/
def ByteView.PrefixOf (u v : ByteView) := u = {v with length := u.length} ∧ u.length ≤ v.length

theorem WindowSlice.prefix (slice : WindowSlice s w v u) (zero : w.start = .lit 0) : u.PrefixOf v := by
  obtain ⟨i,n,start,_,hit⟩ := slice
  simp [zero,readArg,pure,Except.pure] at start
  subst i
  unfold ByteView.window at hit
  split at hit
  · contradiction
  cases hit
  refine ⟨by simp,?_⟩
  simp_all

theorem WindowSlice.enlarge (slice : WindowSlice s w u child) (pre : u.PrefixOf v) : WindowSlice s w v child := by
  obtain ⟨i,n,a,b,hit⟩ := slice
  refine ⟨i,n,a,b,?_⟩
  obtain ⟨same,room⟩ := pre
  unfold ByteView.window at hit ⊢
  split at hit
  · contradiction
  rw [if_neg (by omega)]
  rw [same] at hit
  exact hit

theorem Portion.within (r : Portion s parent child w) (width : ∀ x, w = some x → x.stride ≤ n) :
    ByteOrigin.Within (extent parent n) (extent child n) := by
  cases w with
  | none => cases r; exact .refl _
  | some x => exact WindowSlice.within r (width x rfl)

private theorem touched (r : WindowSlice s w parent child) (width : w.stride = n)
    (hit : covers (extent child n) region pos) :
    ∃ i k, readArg s w.start = .ok i ∧ readArg s w.count = .ok k ∧
      parent.start + i.toNat * n ≤ pos ∧ pos < parent.start + (i.toNat + k.toNat) * n := by
  obtain ⟨i,k,lo,hi,view⟩ := r
  refine ⟨i,k,lo,hi,?_⟩
  unfold ByteView.window at view
  split at view <;> cases view
  simp only [covers,ByteView.extent_length,width] at hit
  simp only [extent,Nat.add_mul] at hit ⊢
  by_cases empty : k.toNat = 0 <;> simp [empty] at hit <;> omega

theorem WindowSlice.empty (r : WindowSlice s w parent child) (zero : w.count = .lit 0)
    (hit : covers (extent child n) region pos) : False := by
  obtain ⟨_,_,_,read,view⟩ := r
  rw [zero] at read
  cases read
  unfold ByteView.window at view
  split at view <;> cases view
  simp [covers,extent] at hit
  omega

/-- Adjacent element ranges remain disjoint in bytes. Empty ranges can
    share the parent's address but cover no bytes. -/
theorem Portion.apart (left : Portion s parent x a) (right : Portion s parent y b)
    (aw : ∀ w, a = some w → w.stride = n) (bw : ∀ w, b = some w → w.stride = n)
    (ok : windowsApart a b = true) (l : covers (extent x n) r i) (h : covers (extent y n) r i) : False := by
  cases a <;> cases b
  · contradiction
  · exact WindowSlice.empty right (by simpa [windowsApart] using ok) h
  · exact WindowSlice.empty left (by simpa [windowsApart] using ok) l
  · simp only [windowsApart,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,u,un,ux,uy⟩ := touched left (aw _ rfl) l
    obtain ⟨_,_,v,vn,vx,vy⟩ := touched right (bw _ rfl) h
    rcases ok with ((zero | zero) | before) | before
    · exact WindowSlice.empty left zero l
    · exact WindowSlice.empty right zero h
    · have := Nat.mul_le_mul_right n (ByteRanges.Window.before_sound before u un v)
      omega
    · have := Nat.mul_le_mul_right n (ByteRanges.Window.before_sound before v vn u)
      omega

end Vive.Core.Reference
