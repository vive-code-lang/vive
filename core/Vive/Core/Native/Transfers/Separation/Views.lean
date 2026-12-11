-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Reference.Preparation
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Check.CallAccess

/-! Two source views are separate when they cover disjoint allocation
    coordinates. A successful call can narrow either operand. Sibling
    windows can also establish separation within a single operand. -/
namespace Vive.Core.Native.Transfers.Separation
open Reference Interleaving
variable {s t : Slots} {a b : Nat} {v : ByteView}

def Apart (u v : ByteView) := ∀ r pos, covers u r pos → ¬covers v r pos

theorem Apart.bounds (apart : Apart u v) (src : n ≤ u.length) (dst : n ≤ v.length) :
    u.region ≠ v.region ∨ u.start+n ≤ v.start ∨ v.start+n ≤ u.start := by
  by_cases same : u.region = v.region
  · by_cases before : u.start+n ≤ v.start
    · exact .inr (.inl before)
    by_cases after : v.start+n ≤ u.start
    · exact .inr (.inr after)
    exfalso
    apply apart u.region (max u.start v.start) <;> simp only [covers,same,true_and] <;> omega
  · exact .inl same

def Separate (s : Slots) (i j : Nat) :=
  ∀ x y, s[i]! = some (.byteView x) → s[j]! = some (.byteView y) → Apart x y

theorem Separate.retain (h : Separate s a b) (left : t[a]? = s[a]?) (right : t[b]? = s[b]?) : Separate t a b := by
  unfold Separate at *
  simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,left,right] using h

theorem Separate.entry (h : Separate t a b) (x : a < t.size) (y : b < t.size) : Separate (entrySlots q t) a b :=
  h.retain (Array.getElem?_append_left x) (Array.getElem?_append_left y)

private theorem viewed {i : Nat} (h : t[i]! = some (.byteView v)) : t[i]? = some (some (.byteView v)) := by
  cases found : t[i]? <;> simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,found] at h
  simp [h]

theorem Separate.call (h : Separate s a b) (done : prepareCall s xs ws = .ok (some (actual,parents)))
    (arg : xs[i]? = some a) (next : xs[j]? = some b) : Separate actual i j := by
  intro u v ai aj r pos l right
  obtain ⟨parent,p,h₁,h₂,h₃⟩ := prepare_byte_view done arg (viewed ai)
  obtain ⟨other,k,k₁,k₂,k₃⟩ := prepare_byte_view done next (viewed aj)
  apply h _ _ p k r pos
  · unfold covers at l ⊢
    exact ⟨h₁.symm.trans l.1,by omega,by omega⟩
  · unfold covers at right ⊢
    exact ⟨k₁.symm.trans right.1,by omega,by omega⟩

private theorem ordered {u v t : Arg} (before : windowBefore u v t)
    (left : readArg s u = .ok i) (count : readArg s v = .ok n) (right : readArg s t = .ok j) :
    i.toNat+n.toNat ≤ j.toNat := by
  unfold windowBefore at before
  rcases Bool.or_eq_true_iff.mp before with same | literal
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
    cases left
    cases Except.ok.inj (count.symm.trans right)
    simp
  · cases u <;> cases v <;> cases t <;> try contradiction
    cases left; cases count; cases right
    exact of_decide_eq_true literal

private theorem bounds {parent : ByteView} (hit : parent.window pos len = some v) (cover : covers v r k) :
    0 < len ∧ parent.start+pos ≤ k ∧ k < parent.start+pos+len := by
  unfold ByteView.window at hit
  split at hit
  · contradiction
  cases Option.some.inj hit
  unfold covers at cover
  by_cases empty : len=0 <;> simp [empty] at cover <;> omega

theorem windows (disjoint : windowsApart (some x) (some y)) (left : WindowSlice s x base u)
    (right : WindowSlice s y base v) : Apart u v := by
  rintro r k u_in v_in
  obtain ⟨i,n,i_,n_,read⟩ := left
  obtain ⟨j,m,j_,m_,write⟩ := right
  have lo := bounds read u_in
  have hi := bounds write v_in
  simp only [windowsApart,Bool.or_eq_true_iff,decide_eq_true_eq] at disjoint
  rcases disjoint with ((empty|empty)|fwd)|rev
  · rw [empty] at n_
    cases n_
    simp at lo
  · rw [empty] at m_
    cases m_
    simp at hi
  · have := ordered fwd i_ n_ j_; omega
  · have := ordered rev j_ m_ i_; omega

def Split (args : List Nat) (ws : List CallWindow) (i j : Nat) :=
  (∀ w ∈ ws, w.position < args.length) ∧ (ws.map (·.position)).Nodup ∧
    ∃ x ∈ ws, ∃ y ∈ ws, x.position = i ∧ y.position = j ∧ windowsApart (some x) (some y)
instance : Decidable (Split xs ws i j) := by unfold Split; infer_instance

theorem Split.call (h : Split xs ws i j) (same : xs[i]! = xs[j]!) (done : prepareCall s xs ws = .ok (some (actual,parents))) :
    Separate actual i j := by
  obtain ⟨fit,unique,x,mx,y,my,rfl,rfl,apart⟩ := h
  rcases prepare_exact ws (preparedInputs done fit) unique with denied|⟨_,_,eq,slices⟩
  · rw [done] at denied; cases denied
  cases done.symm.trans eq
  obtain ⟨v,u,left,lu,one⟩ := slices x mx
  obtain ⟨w,t,right,rt,two⟩ := slices y my
  rw [←same] at right
  cases Value.byteView.inj (Option.some.inj (left.symm.trans right))
  rintro u' t' at_u at_t
  cases Value.byteView.inj (Option.some.inj (lu.symm.trans at_u))
  cases Value.byteView.inj (Option.some.inj (rt.symm.trans at_t))
  exact windows apart one two

end Vive.Core.Native.Transfers.Separation
