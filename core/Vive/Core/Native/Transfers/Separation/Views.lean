-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Reference.WindowSeparation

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

def Separate (s : Slots) (i j : Nat) (width := 1) :=
  ∀ x y, s[i]! = some (.byteView x) → s[j]! = some (.byteView y) → Apart (x.extent width) (y.extent width)

theorem Separate.retain (h : Separate s a b) (left : t[a]? = s[a]?) (right : t[b]? = s[b]?) : Separate t a b := by
  unfold Separate at *
  simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,left,right] using h

theorem Separate.entry (h : Separate t a b) (x : a < t.size) (y : b < t.size) : Separate (entrySlots q t) a b :=
  h.retain (Array.getElem?_append_left x) (Array.getElem?_append_left y)

theorem Separate.narrow (h : Separate s a b n) (left : ByteOrigin.Descends s[a]! t[i]! n)
    (right : ByteOrigin.Descends s[b]! t[j]! n) : Separate t i j n := by
  intro x y a b r k src dst
  obtain ⟨u,hu,lo⟩ := left _ a
  obtain ⟨v,hv,hi⟩ := right _ b
  exact h _ _ hu hv r k (src.inside lo) (dst.inside hi)

/-- Byte transfers can coexist with unrelated object projections. -/
def Bytes (ws : List CallWindow) (i j : Nat) :=
  ∀ w ∈ ws, w.position = i ∨ w.position = j → w.stride = 1
instance : Decidable (Bytes ws i j) := by unfold Bytes; infer_instance

theorem Separate.call (h : Separate s a b) (done : prepareCall s xs ws = .ok (some (actual,parents)))
    (arg : xs[i]? = some a) (next : xs[j]? = some b) (bytes : Bytes ws i j) : Separate actual i j := by
  exact h.narrow (ByteOrigin.Descends.narrowed done arg (fun w hit at_ => bytes w hit (.inl at_)))
    (ByteOrigin.Descends.narrowed done next (fun w hit at_ => bytes w hit (.inr at_)))

def Split (args : List Nat) (ws : List CallWindow) (i j : Nat) :=
  (∀ w ∈ ws, w.position < args.length) ∧ (ws.map (·.position)).Nodup ∧
    ∃ x ∈ ws, ∃ y ∈ ws, x.position = i ∧ y.position = j ∧ windowsApart (some x) (some y)
instance : Decidable (Split xs ws i j) := by unfold Split; infer_instance

theorem Split.call (h : Split xs ws i j) (units : ∀ w ∈ ws, w.position = i ∨ w.position = j → w.stride = n)
    (same : xs[i]! = xs[j]!) (done : prepareCall s xs ws = .ok (some (actual,parents))) :
    Separate actual i j n := by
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
  intro r pos l h
  exact Portion.apart (a := some x) (b := some y) (n := n) one two (by simpa using units x mx (.inl rfl))
    (by simpa using units y my (.inr rfl)) apart l h

end Vive.Core.Native.Transfers.Separation
