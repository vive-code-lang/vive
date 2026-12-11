import Vive.SystemOps
import Vive.Memory.Check

namespace Vive.Analysis.Copy

open System Memory

/-- Independent owner slots never name the same live bank. Within one owner
    only constant ranges whose mathematical endpoints are separate qualify. -/
def disjoint (dst : Nat) (offset : Arg) (src : Nat) (start count : Arg) : Bool :=
  dst != src || match offset, start, count with
    | .lit d, .lit s, .lit n => decide (d.toNat + n.toNat ≤ s.toNat ∨ s.toNat + n.toNat ≤ d.toNat)
    | _, _, _ => false

theorem banks_ne {state : State} {dst src : Nat} {dest source : Row}
    (rep : Rep territory ctx state) (different : dst ≠ src)
    (hd : state[dst]? = some dest) (hs : state[src]? = some source) :
    dest.bank ≠ source.bank := by
  intro same
  have distinct : (banks state).Nodup := rep.bankPerm.nodup_iff.mpr rep.unique
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hd
  apply different
  apply List.getElem?_inj (xs := banks state) (by simpa [banks] using bound) distinct
  simp [banks, List.getElem?_map, hd, hs, same]

/-- The regions chosen for memcpy are disjoint in the Core store. A nonempty
    live owner is represented by its own native allocation; grow and move
    preserve this property. Zero-sized owners need no pointer arithmetic. -/
theorem disjoint_sound (rep : Rep territory ctx state)
    (hd : state[dst]? = some dest) (hs : state[src]? = some source)
    (di : offset.eval state = some d) (si : start.eval state = some s) (len : count.eval state = some n)
    (selected : disjoint dst offset src start count = true) :
    (Span.mk dest.bank d.toNat n.toNat).disjoint ⟨source.bank, s.toNat, n.toNat⟩ := by
  rcases Bool.or_eq_true_iff.mp selected with different | ranges
  · exact Or.inl (banks_ne rep (by simpa using different) hd hs)
  · cases offset <;> cases start <;> cases count <;> simp_all [Vive.Core.IR.Arg.eval, Span.disjoint]

/-- The native guard subtracts only after checking each offset. It permits
    precisely the copies accepted by the source, including empty end slices. -/
theorem guard_exact {dst src : Row} (hd : dst.val = .owner e a) (hs : src.val = .owner f b)
    (d s n : Nat) : (dst.copy? src d s n).isSome =
    decide (d ≤ a.size ∧ n ≤ a.size - d ∧ s ≤ b.size ∧ n ≤ b.size - s) := by
  simp only [Row.copy?, hd, hs]
  split
  · exact (decide_eq_true (by omega)).symm
  · exact (decide_eq_false (by omega)).symm

end Vive.Analysis.Copy
