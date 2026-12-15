-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Step

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal

/-- Each step sees the exact filtered prefix at its original rank. -/
abbrev Turns := Nat → Tape → Tape → Prop

inductive History (ran : Turns) (start : Tape) : Nat → Tape → Prop where
  | nil : History ran start 0 start
  | next (prev : History ran start k s) (here : ran k s t) : History ran start (k+1) t

theorem history (ran : Turns) (ready : Current v 0 start 0) (count : Nat)
    (each : ∀ i, i < count → ∀ s, Current v 0 s i → ∃ t, ran i s t ∧ Current v 0 t (i+1) ∧ s.path.Same t.path) :
    ∃ t, History ran start count t ∧ Current v 0 t count ∧ start.path.Same t.path := by
  induction count with
  | zero => exact ⟨start,.nil,ready,.refl _⟩
  | succ n ih =>
    obtain ⟨s,h,now,same⟩ := ih (fun i low => each i (by omega))
    obtain ⟨t,done,advanced,held⟩ := each n (by omega) s now
    exact ⟨t,.next h done,advanced,same.trans held⟩

def readOnly (v : Arena) (f : Choice) (i : Nat) := f i = none ∨ f i = some (v.value i)

def turn (set : Bool) (v : Arena) (f : Choice) (p : Checked) (pol : RunPolicy)
    (q : Method → CheckedProc) (m : Memory) : Turns := fun i s t =>
  let u := scan v f i
  let ticket := box set (u.read v t i)
  let result := box set ((scan v f (i+1)).image v t)
  ∃ a b c, Returns p pol a (Machine.frame (q .next) (atRank set u v s none)) m true #[none,some ticket] m ∧
    Returns p pol b (Machine.frame (q .key) #[ref ticket,none]) m true #[ref ticket,ref (v.key i)] m ∧
    if (f i).isSome then
      Returns p pol c (Machine.frame (q .keep) #[some ticket,none]) m true #[none,some result] m
    else
      Returns p pol c (Machine.frame (q .remove) #[some ticket,none,none]) m true #[none,some (removed set v i),some result] m

variable {set : Bool} {v : Arena} {q : Method → CheckedProc}

theorem readTurn (body : ∀ op : Method, op.Impl p (q op) set) (space : v.cells.size ≤ v.links.size)
    (live : i < v.n) (choice : readOnly v f i) (ready : Current v 0 s i) :
    ∃ t, turn set v f p pol q m i s t ∧ Current v 0 t (i+1) ∧ s.path.Same t.path := by
  let u := scan v f i
  have store := Prefix.scanned v f (Nat.le_of_lt live)
  have hit := store.holds live (Nat.le_refl _)
  have room := store.room space live
  have selected : visit v 0 i = some i := by simp [visit,live]
  obtain ⟨a,_,_,mem,got,t,rfl,rfl,freed,after_,same,_⟩ := step (pol:=pol) (m:=m) (body .next) u ready
  subst mem
  rw [selected] at got
  obtain ⟨b,view⟩ := key (pol:=pol) (m:=m) (body .key) t live hit
  refine ⟨t,?_,by simpa [after,selected,past] using after_,same⟩
  rcases choice with drop|save
  · obtain ⟨c,done⟩ := remove (pol:=pol) (m:=m) (body .remove) t live room hit
    refine ⟨a,b,c,got,view,?_⟩
    rw [scan,drop]
    exact done
  · obtain ⟨c,done⟩ := keep (pol:=pol) (m:=m) (body .keep) t live room
    refine ⟨a,b,c,got,view,?_⟩
    rw [scan,save,State.decide,State.unchanged hit]
    exact done

theorem readHistory (body : ∀ op : Method, op.Impl p (q op) set) (space : v.cells.size ≤ v.links.size)
    (count : k ≤ v.n) (choice : ∀ i, i < k → readOnly v f i) (ready : Current v 0 start 0) :
    ∃ t, History (turn set v f p pol q m) start k t ∧ Current v 0 t k ∧ start.path.Same t.path :=
  history _ ready k fun i low _ now => readTurn body space (Nat.lt_of_lt_of_le low count) (choice i low) now

end Retain

end ViveProofs.Libraries.BTree
