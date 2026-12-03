-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Bits
import Vive.Core.Optimize.BitDemand.Flow
import Vive.Core.Reference.Primitive

/-! Live words and their immutable references may differ outside the demanded bits. Frames agree on every other value and on occupancy. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow

inductive ValueBits (m : UInt64) : Value → Value → Prop where
  | same : ValueBits m a a
  | word : Agrees m a b → ValueBits m (.word a) (.word b)
  | ref : ValueBits m a b → ValueBits m (.reference a) (.reference b)

abbrev CellBits (m : UInt64) := Option.Rel (ValueBits m)

structure Aligned (need : Need) (s t : Slots) : Prop where
  size : s.size = t.size
  cell : ∀ i : Nat, CellBits (need i) s[i]?.join t[i]?.join

theorem Within.refl : Within m m := by simp [Within]

theorem Within.total : Within m all := by change m &&& -1 = m; simp

theorem Within.left : Within m (m ||| n) := by
  apply ext; intro i _; simp; exact Or.inl

theorem Within.right : Within n (m ||| n) := by
  apply ext; intro i _; simp; exact Or.inr

theorem supports_all {row : Row} (ok : supports row d) (i : Nat) : Within (d i) (row.need i) := by
  by_cases h : i < row.size
  · exact ok i (List.mem_range.mpr h)
  · have eq : row[i]? = none := Array.getElem?_eq_none (by omega)
    rw [Row.need,eq]; exact Within.total

theorem ValueBits.restrict (h : ValueBits m a b) (sub : Within n m) : ValueBits n a b := by
  induction h with
  | same => exact .same
  | word x => exact .word (x.restrict sub)
  | ref _ ih => exact .ref ih

theorem ValueBits.trans (h : ValueBits m a b) (g : ValueBits m b c) : ValueBits m a c := by
  induction h generalizing c with
  | same => exact g
  | word r =>
    cases g with
    | same => exact .word r
    | word t => exact .word (Eq.trans r t)
  | ref r ih =>
    cases g with
    | same => exact .ref r
    | ref t => exact .ref (ih t)

theorem ValueBits.equal (h : ValueBits all a b) : a = b := by
  induction h with
  | same => rfl
  | word x => rw [complete.mp x]
  | ref _ ih => rw [ih]

theorem ValueBits.release (h : ValueBits m a b) (mem) : Reference.release a mem = Reference.release b mem := by
  cases h <;> simp [Reference.release]

theorem CellBits.same {m a} : CellBits m a a := by
  cases a
  · exact .none
  · exact .some .same

theorem CellBits.restrict {a b} (h : CellBits m a b) (sub : Within n m) : CellBits n a b := by
  cases h with
  | none => exact .none
  | some r => exact .some (r.restrict sub)

theorem CellBits.trans {a b c} (h : CellBits m a b) (g : CellBits m b c) : CellBits m a c := by
  cases h with
  | none => exact g
  | some r => cases g with | some t => exact .some (r.trans t)

theorem CellBits.equal {a b} (h : CellBits all a b) : a = b := by
  cases h with
  | none => rfl
  | some r => rw [r.equal]

namespace Aligned
variable {d e : Need} {s t : Slots} {i : Nat}

theorem same {s : Slots} : Aligned d s s := ⟨rfl,fun _ => CellBits.same⟩

theorem trans (h : Aligned d s t) (k : Aligned d t u) : Aligned d s u :=
  ⟨h.size.trans k.size,fun i => CellBits.trans (h.cell i) (k.cell i)⟩

theorem equal (h : Aligned total s t) : s = t := by
  apply Array.ext h.size
  intro i si ti
  simpa [si,ti] using CellBits.equal (h.cell i)

theorem restrict (h : Aligned d s t) (sub : ∀ i, Within (e i) (d i)) : Aligned e s t :=
  ⟨h.size,fun i => (h.cell i).restrict (sub i)⟩

theorem supported {row : Row} (h : Aligned row.need s t) (ok : supports row d) : Aligned d s t :=
  h.restrict (supports_all ok)

theorem left (h : Aligned (union d e) s t) : Aligned d s t := h.restrict (fun _ => Within.left)
theorem right (h : Aligned (union d e) s t) : Aligned e s t := h.restrict (fun _ => Within.right)

theorem retains (h : Aligned (update d i m) s t) : Aligned d s t := by
  apply h.restrict
  intro j
  unfold update
  split <;> first | exact Within.right | exact Within.refl

theorem observed (h : Aligned (update d i m) s t) : CellBits m s[i]?.join t[i]?.join := by
  apply (h.cell i).restrict
  simpa [update] using (Within.left (m := m) (n := d i))

theorem rests (h : Aligned (read d arg m) s t) : Aligned d s t := by
  cases arg
  · exact h
  · exact h.retains

theorem write (held : s.size = t.size) (rest : ∀ j ≠ i, CellBits (d j) s[j]?.join t[j]?.join)
    (current : CellBits (d i) a b) : Aligned d (s.set! i a) (t.set! i b) := by
  refine ⟨by simpa,?_⟩
  intro j
  by_cases eq : i = j
  · subst j
    by_cases known : i < t.size
    · simpa [held,known] using current
    · simpa [Array.getElem?_setIfInBounds,held,known] using (CellBits.same (m := d i) (a := none))
  · simpa [eq] using rest j (Ne.symm eq)

theorem set (h : Aligned (keep d i) s t) (current : CellBits (d i) a b) :
    Aligned d (s.set! i a) (t.set! i b) :=
  write h.size (fun j ne => by simpa [keep,ne] using h.cell j) current

theorem reset (h : Aligned d s t) (current : CellBits (d i) a b) :
    Aligned d (s.set! i a) (t.set! i b) := write h.size (fun j _ => h.cell j) current

end Aligned

end ViveProofs.Optimization.BitDemand
