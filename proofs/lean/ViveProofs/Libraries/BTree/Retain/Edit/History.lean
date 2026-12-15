-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Edit.Header
import ViveProofs.Libraries.BTree.Retain.History

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Edit

open Traversal

def turn (v : Arena) (f : Choice) (p : Checked) (pol : RunPolicy)
    (q : Method → CheckedProc) (m : Memory) : Turns := fun i s t =>
  let u := scan v f i
  let held := ticket u v t i
  let result := (scan v f (i+1)).image v t
  ∃ a b c, Returns p pol a (Machine.frame (q .next) (Next.args u v s none)) m true #[none,some held,some (v.value i)] m ∧
    Returns p pol b (Machine.frame (q .key) #[ref held,none]) m true #[ref held,ref (v.key i)] m ∧
    match f i with
    | some x => Returns p pol c (Machine.frame (q .keep) #[some held,some x,none]) m true #[none,none,some result] m
    | none => Returns p pol c (Machine.frame (q .remove) #[some held,none,none]) m true #[none,some (v.key i),some result] m

variable {v : Arena} {q : Method → CheckedProc}

theorem editTurn (body : ∀ op : Method, op.Impl p (q op)) (space : v.cells.size ≤ v.links.size)
    (live : i < v.n) (ready : Current v 0 s i) (f : Choice) :
    ∃ t, turn v f p pol q m i s t ∧ Current v 0 t (i+1) ∧ s.path.Same t.path := by
  let u := scan v f i
  have store := Prefix.scanned v f (Nat.le_of_lt live)
  have selected : visit v 0 i = some i := by simp [visit,live]
  obtain ⟨a,_,_,mem,got,t,rfl,rfl,freed,after_,same,_⟩ := Next.worker (pol:=pol) (m:=m) (body .next) u ready
    (fun _ => store.holds live (Nat.le_refl _))
  subst mem
  rw [selected] at got
  obtain ⟨b,view⟩ := Key.worker (p:=p) (pol:=pol) (m:=m) (body .key) u v t i
  refine ⟨t,?_,by simpa [after,selected,past] using after_,same⟩
  cases choice : f i with
  | none =>
    obtain ⟨c,done⟩ := Remove.worker (p:=p) (pol:=pol) (m:=m) (body .remove) t live (store.room space live)
    refine ⟨a,b,c,got,view,?_⟩
    rw [scan,choice]; exact done
  | some val =>
    obtain ⟨c,done⟩ := Keep.worker (pol:=pol) (m:=m) (body .keep) t store live space val
    refine ⟨a,b,c,got,view,?_⟩
    rw [scan,choice]; exact done

theorem history (body : ∀ op : Method, op.Impl p (q op)) (space : v.cells.size ≤ v.links.size)
    (count : k ≤ v.n) (f : Choice) (ready : Current v 0 start 0) :
    ∃ t, History (turn v f p pol q m) start k t ∧ Current v 0 t k ∧ start.path.Same t.path :=
  Retain.history _ ready k fun _ low _ now => editTurn body space (Nat.lt_of_lt_of_le low count) now f

/-- Both map visits consume and return the same scan. Only a read-only
    keep must leave the resident value unchanged. -/
theorem mixed (edit : ∀ op : Method, op.Impl p (q op))
    {r : Retain.Method → CheckedProc} (read : ∀ op : Retain.Method, op.Impl p (r op) false)
    (space : v.cells.size ≤ v.links.size) (count : k ≤ v.n) (ready : Current v 0 start 0)
    (borrow : Nat → Bool) (choice : ∀ i, i < k → borrow i → readOnly v f i) :
    ∃ t, History (fun i => if borrow i then Retain.turn false v f p pol r m i else turn v f p pol q m i)
      start k t ∧ Current v 0 t k ∧ start.path.Same t.path := by
  refine Retain.history _ ready k ?_
  intro i low s now
  have live := Nat.lt_of_lt_of_le low count
  by_cases view : borrow i
  · simpa only [view,↓reduceIte] using readTurn (pol:=pol) (m:=m) read space live (choice i low view) now
  · simpa only [view,↓reduceIte] using editTurn (pol:=pol) (m:=m) edit space live now f

end Retain.Edit

end ViveProofs.Libraries.BTree
