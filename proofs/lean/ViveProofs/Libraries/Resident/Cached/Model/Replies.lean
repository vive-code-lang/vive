-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Reads

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

theorem Ready.last (h : Ready plan xs) (hit : xs.size ≠ 0) :
    ∃ ys k, xs = ys.push (pair k) ∧ Ready plan ys ∧ plan.Ready k := by
  obtain ⟨ys,x,rfl⟩ := Array.eq_push_of_size_ne_zero hit
  obtain ⟨k,eq,ready⟩ := h ys.size (by simp)
  have last_ : x = pair k := by simpa [contents] using eq
  subst x
  refine ⟨ys,k,rfl,?_,ready⟩
  intro j low
  have pre := h j (by simp only [Array.size_push]; omega)
  simpa only [before_push low] using pre

abbrev SettleSpec := Value → Memory → Bool → Memory → Prop

def empty (cap : Nat) (m : Memory) := { m with held := m.held - cap }

/-- Each key is removed from the back, passed to settlement and
    consumed. The traversal continues after a declined callback. -/
inductive Replies (cap : Nat) (spec : SettleSpec) : Storage → Memory → List Bool → Memory → Prop where
  | done : Replies cap spec #[] m [] (empty cap m)
  | next (call : spec k m ok after) (rest : Replies cap spec xs after rs next_) :
      Replies cap spec (xs.push (pair k)) m (ok::rs) next_

theorem Replies.size (r : Replies cap spec xs m rs after) : xs.size = rs.length := by
  induction r with
  | done => rfl
  | next _ _ ih => simp [ih]

theorem Replies.calls (r : Replies cap spec xs m rs after) (low : i < xs.size) :
    ∃ prior ok next_, rs[xs.size-1-i]? = some ok ∧ spec (KeySort.key (contents xs i)) prior ok next_ := by
  induction r with
  | done => simp at low
  | @next k m ok t xs rs _ call rest ih =>
    simp only [Array.size_push] at low ⊢
    by_cases hit : i = xs.size
    · subst i
      rw [show xs.size+1-1-xs.size = 0 by omega,show contents (xs.push (pair k)) xs.size = pair k by simp [contents]]
      exact ⟨m,ok,t,rfl,call⟩
    · have first : i < xs.size := by omega
      rw [show xs.size+1-1-i = (xs.size-1-i)+1 by omega,List.getElem?_cons_succ,before_push first]
      exact ih first

theorem Replies.all (r : Replies cap spec xs m rs after) (ok : rs.all id = true) (i : Nat) (bound : i < xs.size) :
    ∃ prior next_, spec (KeySort.key (contents xs i)) prior true next_ := by
  obtain ⟨u,b,t,hit,call⟩ := r.calls bound
  have mem := List.mem_of_getElem? hit
  have yes : b = true := List.all_eq_true.mp ok b mem
  exact ⟨u,t,yes ▸ call⟩

end ViveProofs.Libraries.Resident.Cached
