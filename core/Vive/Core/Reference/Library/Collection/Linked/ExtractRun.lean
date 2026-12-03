-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Filter

/-! The extraction trace records the returned items separately
    from the surviving list. A keep transfers the replacement
    into the same vacancy and advances; a take emits the node. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Extract
abbrev Reading := Adapter.Call → Prop
inductive History (first put take : Reading) (f : Filter) : Scan → Nat → Scan → List Node → Prop
  | done : History first put take f s 0 s []
  | end_ {s : Scan} : s.todo=[] → first (inspect s) → History first put take f s j out emitted →
      History first put take f s (j+1) out emitted
  | kept {s : Scan} (e : s.todo=n::ns) : f n=some v → first (inspect s) → put (keep (acquire s n ns e) v) →
      History first put take f ((acquire s n ns e).kept v) j out emitted → History first put take f s (j+1) out emitted
  | extracted {s : Scan} (e : s.todo=n::ns) : f n=none → first (inspect s) → take (remove (acquire s n ns e)) →
      History first put take f ((acquire s n ns e).dropped) j out emitted → History first put take f s (j+1) out (n::emitted)
def family (first put take : Reading) := (∀ s,first (inspect s)) ∧ (∀ s v,put (keep s v)) ∧ ∀ s,take (remove s)
theorem picked (s : Scan) (f : Filter) (h : s.todo=n::ns) : step s f=choice (acquire s n ns h) f := by
  unfold step; split
  · simp_all
  · rename_i m ms e
    have ⟨x,y⟩ := List.cons.inj (e.symm.trans h)
    subst m; subst ms; rfl
theorem executes {first put take : Reading} (h : family first put take) (s : Scan) (f : Filter) (n : Nat) :
    History first put take f s n (walk s f n) (yielded s.todo f n) := by
  induction n generalizing s with
  | zero => exact .done
  | succ n ih =>
    rw [walk]
    cases e : s.todo with
    | nil =>
      rw [stop_eq s f e]
      exact History.end_ e (h.1 s) (by simpa [yielded,e] using ih s)
    | cons x xs =>
      let u := acquire s x xs e
      rw [picked s f e]
      change History first put take f s _ (walk ((f x).elim u.dropped u.kept) f n) _
      cases t : f x
      · have old := History.extracted e t (h.1 s) (h.2.2 u) (ih u.dropped)
        simpa [yielded,t,u,acquire,Held.dropped] using old
      · rename_i val
        have new := History.kept e t (h.1 s) (h.2.1 u val) (ih (u.kept val))
        simpa [yielded,t,u,acquire,Held.kept] using new

theorem keeps_memory (s : Scan) (f : Filter) (n : Nat) : (walk s f n).mem=s.mem := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih]; unfold step; split
    · rfl
    · rename_i x xs e
      change ((f x).elim _ _ : Scan).mem=s.mem
      cases f x <;> rfl
end Extract
end Linked

end Vive.Core.Reference.Library.Collection
