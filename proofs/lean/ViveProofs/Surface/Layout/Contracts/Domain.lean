-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Describe
import ViveProofs.Packages.Refinements.Contract

/-! The range consumer enforces present, bounded words for active
    guards and zero in each selected padding position. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

open ViveProofs.Packages.Refinements (accepts_iff)

abbrev Values := Array (Option UInt64)

def word (v : Values) (n : Nat) := v[n]?.join

def tagMatch (v : Values) (g : Nat × Nat) := word v g.1 = some g.2.toUInt64

def active (v : Values) (gs : Guards) := ∀ g ∈ gs, tagMatch v g

def accepts (v : Values) (rs : List WordContract) := ∀ r ∈ rs, r.accepts v

def within (lo hi : Int) (n : Nat) :=
  let x := (lo % (2^64)).toNat
  let y := (hi % (2^64)).toNat
  if lo < 0 ∧ 0 ≤ hi then n ≤ y ∨ x ≤ n else x ≤ n ∧ n ≤ y

/-- A universal unsigned interval contributes no word test. Other
    intervals require a present word with an admitted bit pattern. -/
def Number (v : Values) (off : Nat) (lo hi : Int) :=
  (lo = 0 ∧ hi = 2^64-1) ∨ ∃ x, word v off = some x ∧ within lo hi x.toNat

theorem accepts_interval :
    (interval lo hi edge off gs).accepts v ↔
      active v gs → ∃ x, word v off = some x ∧ within lo hi x.toNat := by
  rw [accepts_iff]
  unfold interval WordContract.contains active tagMatch word within
  by_cases h : lo < 0 ∧ 0 ≤ hi <;> simp [h]

theorem accepts_restrict : accepts v (restrict edge off gs lo hi) ↔ (active v gs → Number v off lo hi) := by
  unfold restrict Number
  by_cases h : lo = 0 ∧ hi = 2^64-1
  · rw [if_pos h]
    exact ⟨fun _ _ => .inl h,fun _ => by simp [accepts]⟩
  rw [if_neg h]
  simp only [h,false_or,accepts,List.forall_mem_singleton,accepts_interval]

theorem accepts_zero : (zero edge off gs).accepts v ↔ (active v gs → word v off = some 0) := by
  rw [accepts_iff]
  change (active v gs → ∃ x, word v off = some x ∧ (zero edge off gs).contains x.toNat x.toNat) ↔ _
  have zero_ (w : UInt64) : (zero edge off gs).contains w.toNat w.toNat ↔ w = 0 := by
    simp [WordContract.contains,zero]
    exact UInt64.toNat_inj (a := w) (b := 0)
  simp only [zero_]
  simp

theorem active_selected :
    active v (selected gs off a) ↔ active v gs ∧ word v off = some a.ordinal.toUInt64 := by
  simp only [active,selected,List.forall_mem_append,List.forall_mem_singleton,tagMatch]

@[simp] theorem accepts_append : accepts v (xs ++ ys) ↔ accepts v xs ∧ accepts v ys := List.forall_mem_append

theorem accepts_flat {xs : List α} {f : α → List WordContract} :
    accepts v (xs.flatMap f) ↔ ∀ x ∈ xs, accepts v (f x) := by
  constructor
  · exact fun h x m r hit => h r (List.mem_flatMap.mpr ⟨x,m,hit⟩)
  · intro h r mem
    obtain ⟨x,m,hit⟩ := List.mem_flatMap.mp mem
    exact h x m r hit

def Blank (v : Values) (off size width : Nat) := ∀ i, size ≤ i → i < width → word v (off+1+i) = some 0

theorem lane_iff : i ∈ List.range' a (b-a) ↔ a ≤ i ∧ i < b := by
  rw [List.mem_range']
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · intro h; exact ⟨i-a,by omega,by omega⟩

theorem accepts_fill : accepts v (fill edge off gs a b) ↔ (active v gs → Blank v off a b) := by
  simp only [accepts,fill,List.forall_mem_map,lane_iff,accepts_zero]
  exact ⟨fun h pass i l r => h i ⟨l,r⟩ pass,fun h i b cur => h cur i b.1 b.2⟩

end ViveProofs.Surface.Layout.Contracts
