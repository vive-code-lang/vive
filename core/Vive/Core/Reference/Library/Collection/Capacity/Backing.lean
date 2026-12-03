-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Target

/-! Relate each policy request to the old and new physical capacities.
    Expansion charges the difference. Shrinking obtains the new
    backing before releasing the old one. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
variable {s : Style} {m : Mode} {r : Request s} {n : Scalar}
def desired (s : Style) (n : Scalar) := if s.packed then Construction.Text.align n else n
abbrev previous (r : Request s) := s.backing r.source.cap
abbrev destination_ (r : Request s) (m : Mode) := s.backing (next r m)
abbrev asks (r : Request s) (m : Mode) (n : Scalar) := agrees r m (.ask (index r.input n))
private theorem physical (h : asks r m n) (pack : s.packed) :
    index r.input (desired s n)=destination_ r m := by
  have pos := h.2.2 pack
  have size : index r.input n ≤ maxBytes := by rw [pos]; simpa [Style.limit,pack] using h.2.1
  simp [desired,pack,Construction.Text.aligned size,pos,destination_,Style.backing]
theorem requested (h : asks r m n) :
    clamp m.grow (previous r) r.source.len (index r.input (desired s n))=destination_ r m := by
  by_cases p : s.packed
  · rw [physical h p]
    have logical : next r m=clamp m.grow r.source.cap r.source.len (index r.input n) := h.1
    have len := destination r m
    have encl := encloses s (next r m)
    unfold clamp at logical ⊢
    split <;> rename_i b <;> simp only [b,Bool.false_eq_true,↓reduceIte] at logical
    · exact Nat.max_eq_right (monotone s (show r.source.cap≤next r m by omega))
    · rw [Nat.max_eq_right (show r.source.len≤destination_ r m from Nat.le_trans len encl)]
      exact Nat.min_eq_right (monotone s (show next r m≤r.source.cap by omega))
  · simp only [desired,previous,destination_,Style.backing,p,Bool.false_eq_true,↓reduceIte]
    exact h.1.symm
private theorem demand_eq (s : Style) (m : Mode) (n : Scalar) :
    demand s m n = if m.grow then Demand.grow cells (desired s n) else Demand.shrink cells (desired s n) := rfl
@[simp] theorem creates (s : Style) (m : Mode) (n : Scalar) : (demand s m n).creates=0 := by
  rw [demand_eq]; split <;> rfl
@[simp] theorem old_cap (r : Request s) : cells.cap r.input=previous r := by unfold Source.cap; rw [load]; rfl
@[simp] theorem len (r : Request s) : cells.len r.input=r.source.len := by unfold Source.len; rw [load]; rfl
theorem allocation (h : asks r m n) : (demand s m n).alloc r.input=charge r (next r m) := by
  have eq := requested h
  change _ = if destination_ r m<previous r then destination_ r m else destination_ r m-previous r
  by_cases grow : m.grow <;> simp [demand_eq,clamp,grow,Demand.alloc] at eq ⊢
  all_goals repeat' split
  all_goals omega
theorem release (h : asks r m n) : (demand s m n).relinquish r.input=released r (next r m) := by
  have eq := requested h
  change _ = if destination_ r m<previous r then previous r else 0
  by_cases grow : m.grow <;> simp [demand_eq,clamp,grow,Demand.relinquish] at eq ⊢
  all_goals repeat' split
  all_goals omega
theorem storage (h : asks r m n) (id : Nat) :
    (demand s m n).build r.input id = Value.buffer (destination_ r m) r.source.items := by
  rw [←requested h,demand_eq]
  cases g : m.grow
  · simp only [Bool.false_eq_true,↓reduceIte,Demand.build,load]; rfl
  · simp only [↓reduceIte,Demand.build,load,Demand.grown]
    let k := index r.input (desired s n)
    let old := previous r
    change (if k≤old then Value.buffer old _ else Value.buffer k _)=Value.buffer (max old k) _
    split
    · rename_i e; rw [Nat.max_eq_left e]
    · rename_i e; rw [Nat.max_eq_right (Nat.le_of_not_ge e)]
theorem request (h : asks r m n) :
    (demand s m n).ask r.input r.input.mem=Reference.request r.policy r.mem (charge r (next r m)) := by
  simp [Demand.ask,allocation h]
end Capacity

end Vive.Core.Reference.Library.Collection
