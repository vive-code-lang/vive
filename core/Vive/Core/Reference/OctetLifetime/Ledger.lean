-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Issue

namespace Vive.Core.Reference.OctetLifetime
/-- Count live claims to a region with the given initialized extent. -/
abbrev Counts := Nat → Nat → Nat
namespace Counts

def empty : Counts := fun _ _ => 0
def add (f g : Counts) : Counts := fun r n => f r n + g r n
def ticket (r n : Nat) : Counts := fun s m => if r = s ∧ n = m then 1 else 0

theorem empty_add (f : Counts) : add empty f = f := by funext r n; exact Nat.zero_add _
theorem add_empty (f : Counts) : add f empty = f := rfl
theorem assoc (f g h : Counts) : add (add f g) h = add f (add g h) := by funext r n; exact Nat.add_assoc _ _ _
theorem swap (f g : Counts) : add f g = add g f := by funext r n; exact Nat.add_comm _ _

end Counts

open Counts
variable {m n : Memory} {base here there : Counts} {r width : Nat} {data : ByteArray}

def stock (m : Memory) : Counts := fun r n => if (store m).extent r = some n then 1 else 0

theorem stock_eq (h : stock m = stock n) : (store m).extent = (store n).extent := by
  funext r
  have test (len : Nat) : ((store m).extent r = some len) ↔ ((store n).extent r = some len) := by
    have eq := congrFun (congrFun h r) len
    unfold stock at eq
    split at eq <;> split at eq <;> simp_all
  cases a : (store m).extent r with
  | some k => exact ((test k).mp a).symm
  | none =>
    cases b : (store n).extent r with
    | none => rfl
    | some k => have := (test k).mpr b; rw [a] at this; contradiction

theorem Reclaimed.stock (h : Reclaimed m n (.stored r)) (live : (store m).extent r = some width) :
    add (stock n) (ticket r width) = OctetLifetime.stock m := by
  funext i len
  unfold add OctetLifetime.stock ticket
  by_cases eq : i = r
  · subst i
    have gone : (store n).extent r = none := by simp [Store.extent,h.contents]
    simp [gone,live]
  · simp [Store.extent,h.contents,eq,Ne.symm eq]

private theorem push_stock (h : (store m).Packed) (data : ByteArray) :
    stock {m with regions := m.regions.push data} = add (stock m) (ticket m.regions.size data.size) := by
  funext i len
  change (if ((store m).push data).extent i = some len then 1 else 0) = _
  have outside : (store m).read m.regions.size = none := Store.outside (Nat.le_refl _)
  simp only [Store.extent,Store.read_push h.bounds,show (store m).fst.size = m.regions.size from rfl,
    add,stock,ticket]
  by_cases eq : i = m.regions.size
  · simp [eq,outside]
  · simp [eq,Ne.symm eq]

/-- The physical occupied extents are exactly the entries of the
    initial store plus the outstanding leases of the active frames. -/
structure Inventory (base : Counts) (m : Memory) (here : Counts) : Prop where
  packed : (store m).Packed
  accounts : stock m = add base here

theorem Inventory.initial (h : (store m).Packed) : Inventory (stock m) m empty := ⟨h,rfl⟩

theorem Inventory.claim (h : Inventory base m here) (held : 0 < here r width) : (store m).extent r = some width := by
  have eq := congrFun (congrFun h.accounts r) width
  unfold stock add at eq
  split at eq <;> first | assumption | omega

theorem Inventory.distinct (h : Inventory base m here) : base r width + here r width ≤ 1 := by
  have eq := congrFun (congrFun h.accounts r) width
  unfold stock add at eq
  split at eq <;> omega

theorem Inventory.push (h : Inventory base m here) (data : ByteArray) :
    Inventory base {m with regions := m.regions.push data} (add (ticket m.regions.size data.size) here) := by
  refine ⟨h.packed.bounds.push _,?_⟩
  rw [push_stock h.packed,h.accounts,assoc,swap here]

theorem Inventory.release (h : Inventory base m (add (ticket r width) here)) (returned : Reclaimed m n (.stored r)) :
    Inventory base n here := by
  have known : (store m).extent r = some width := h.claim (by simp [add,ticket]; omega)
  have eq := (returned.stock known).trans h.accounts
  refine ⟨returned.packed,?_⟩
  funext i len
  have same := congrFun (congrFun eq i) len
  unfold add at same ⊢
  omega

theorem Inventory.focus (h : Inventory base m (add here there)) : Inventory (add base there) m here :=
  ⟨h.packed,by rw [h.accounts,assoc,swap here]⟩

theorem Inventory.join (h : Inventory (add base there) m here) : Inventory base m (add here there) :=
  ⟨h.packed,by rw [h.accounts,assoc,swap here]⟩

/-- A normal exit returns the allocator to the original region layout,
    including any preexisting interior vacancies and empty regions. -/
structure Restored (m n : Memory) : Prop where
  extent : (store n).extent = (store m).extent
  count : n.regions.size = m.regions.size
  vacant : ∀ i, n.vacantRegions.contains i = m.vacantRegions.contains i

theorem Inventory.finished (before : (store m).Packed) (after : Inventory (stock m) n empty) :
    Restored m n := by
  have eq := stock_eq (show stock n = stock m from after.accounts)
  obtain ⟨size,holes⟩ := before.positions after.packed eq.symm
  exact ⟨eq,size,holes⟩

theorem Restored.valid (same : Restored m n) : Interleaving.valid n v ↔ Interleaving.valid m v := by
  cases region : v.region
  · rw [valid_extent region,valid_extent region,same.extent]
  · rw [valid_immutable region,valid_immutable region]

theorem Restored.trans (first : Restored m n) (last : Restored n final) : Restored m final :=
  ⟨last.extent.trans first.extent, last.count.trans first.count, fun i => (last.vacant i).trans (first.vacant i)⟩

theorem Restored.packed (h : Restored m n) (before : (store m).Packed) : (store n).Packed := by
  refine ⟨?_, ?_⟩
  · simpa only [Store.Bounded, store, h.vacant, h.count] using before.bounds
  · simpa only [store, h.vacant, h.count] using before.tail

theorem Inventory.restored (h : Inventory base m here) (same : Restored m n) : Inventory base n here := by
  refine ⟨same.packed h.packed, ?_⟩
  rw [←h.accounts]
  funext i k
  simp [stock, same.extent]

end Vive.Core.Reference.OctetLifetime
