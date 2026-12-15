-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Queue.Deferred

namespace ViveProofs.Libraries.BTree.Repack.Queue

open Resident.Stable (Indices)

structure Prepared (t : Size a (h+1) n) (w out : Indices) (top next i : Nat) : Prop where
  id_ : out.id_ = w.id_
  size : out.size = w.size
  header : out.map a = t.keys
  waiting : ∀ j, j < i → Deferred out (a+1+j) (address top j) (t.len j) h (prior a next j)
  untouched : ∀ j, ¬area a top (address top i) j → out.map j = w.map j

namespace Prepared

variable {t : Size a (h+1) n}

theorem init (t : Size a (h+1) n) (sp : Space w a top n) :
    Prepared t w (w.write a t.keys) top next 0 := by
  have hi := sp.full
  have fit := sp.fit
  have width := t.digits
  refine ⟨rfl,Indices.size_write,w.at_write (by omega) (by unfold Size.keys;omega),by omega,?_⟩
  intro j off
  unfold area at off
  exact w.kept (by omega)

theorem step (old : Prepared t w z top next i) (sp : Space w a top n)
    (live : i < t.keys) (digit : 10^(h+1) < UInt64.size) (saved : next < UInt64.size) :
    Prepared t w (reserve t z top next i) top next (i+1) := by
  have narrow : i ≤ 9 := by unfold Size.keys at live; have := t.digits; omega
  have place := sp.node
  have growth := advance top i
  have base : top ≤ address top i := by unfold address; omega
  refine ⟨old.id_,by simp [old.size],?_,?_,?_⟩
  · rw [outside _ _ (by omega) (by omega),old.header]
  · intro j low
    by_cases here : j=i
    · subst j; exact deferred t (sp.move old.size) live digit saved
    have block : top ≤ address top j ∧ address top j+20 ≤ address top i := by unfold address;omega
    refine (old.waiting j (by omega)).move (reserve_size ..) ?_
    intro k valid
    exact outside t z (by omega) (by omega)
  intro j off
  unfold area at off
  rw [outside _ _ (by omega) (by omega)]
  exact old.untouched j (by unfold area;omega)

theorem last (old : Prepared t w z top next t.keys) (sp : Space w a top n) :
    let r := wire z a top t.keys
    Prepared t w r top next t.keys ∧ r.map (a+10+t.keys) = address top t.keys := by
  let r := wire z a top t.keys
  have narrow : t.keys ≤ 9 := by unfold Size.keys; have := t.digits; omega
  have place := sp.node
  have hi := fits t (sp.move old.size) (Nat.le_refl _)
  have fit := (sp.move old.size).fit
  refine ⟨⟨old.id_,by simp [old.size],?_,?_,?_⟩,z.at_write hi.2 (by omega)⟩
  · exact (z.kept (by omega)).trans old.header
  · intro j low
    have base : top ≤ address top j := by unfold address;omega
    refine (old.waiting j low).move wire_size ?_
    intro k valid
    exact z.kept (by omega)
  intro j off
  have : a+10+t.keys ≠ j := by unfold area at off;omega
  exact (z.kept this).trans (old.untouched _ off)

end Prepared

end ViveProofs.Libraries.BTree.Repack.Queue
