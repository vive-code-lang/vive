-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Changes
import ViveProofs.Libraries.BTree.Mutable.Reader
import ViveProofs.Libraries.BTree.Mutable.Put
import ViveProofs.Libraries.BTree.Range.Order

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Range Entry

/-- Mixed calls return each original value once. A visit at either end
    is closed before the next call can use the iterator. -/
inductive History (outside : Nat) (orig : Arena) (f : Nat → Value) (p : Checked) (pol : RunPolicy)
    (get : Bool → CheckedProc) (put : CheckedProc) (m : Memory) :
    Arena → Interval → Paths → List Bool → Arena → Paths → Prop where
  | nil : History outside orig f p pol get put m v x s [] v s
  | end_ (empty : ¬x.live)
      (ran : Returns p pol cost (Machine.frame (get b) (args outside v x s)) m false (args outside v x s) m)
      (rest : History outside orig f p pol get put m v x s ds u out) :
      History outside orig f p pol get put m v x s (b::ds) u out
  | step (at_ : x.pick b = some i) (live : i < v.n) (same : v.key i = orig.key i ∧ v.slot i = orig.slot i)
      (loan : Returns p pol cost (Machine.frame (get b) (args outside v x s)) m true
        #[none,some (ticketOf outside v (x.next b) t i),some (orig.value i)] m)
      (side : Shift.Update s t x b)
      (stored : Returns p pol fuel (Machine.frame put (putArgs outside v (x.next b) t i (f i))) m true
        (putOut outside (Replace.tree v i live (f i)) (x.next b) t) m)
      (rest : History outside orig f p pol get put m (Replace.tree v i live (f i)) (x.next b) t ds u out) :
      History outside orig f p pol get put m v x s (b::ds) u out

variable (outside : Nat) (q : Bool → CheckedProc) (get : ∀ b, Reader.Layout p (q b) b) (put : Put.Layout p w)
  (f : Nat → Value) (ds : List Bool)

include get put

private theorem collect (orig : Arena) (valid : Valid v) (pos : Ready v x s)
    (keys : v.key = orig.key) (slots : v.slot = orig.slot)
    (unread : ∀ i, x.has i → v.value i = orig.value i) :
    ∃ u out, History outside orig f p pol q w m v x s ds u out ∧ Valid u ∧
      Changes v u f (· ∈ x.selected ds) ∧ Ready u (x.consume ds) out ∧ s.Same out := by
  induction ds generalizing v x s with
  | nil => exact ⟨v,s,.nil,valid,.init (by simp [Interval.selected]),pos,.refl _⟩
  | cons b bs ih =>
    obtain ⟨_,t,ran,next_,side⟩ := Reader.worker (pol:=pol) (m:=m) (get b) outside pos
    by_cases h : x.live
    · let i := x.rank b
      have pick : x.pick b = some i := by simp [Interval.pick,h,i]
      have live : i < v.n := inside pos.upper h
      let new := Replace.tree v i live (f i)
      obtain ⟨_,stored⟩ := Put.worker (pol:=pol) (m:=m) put outside v live (f i) (x.next b) t
      have changed := Changes.one live f
      have more : ∀ j, (x.next b).has j → new.value j = orig.value j := by
        intro j yes
        obtain ⟨here,ne⟩ := (x.take_one b j).1 yes
        exact (changed.original j (by simpa [pick] using ne)).trans (unread j here)
      obtain ⟨u,out,rest,ok,edits,final_,same⟩ := ih (Replace.valid live (f i) valid)
        (ready live (f i) next_) keys slots more
      have before : v.value (x.rank b) = orig.value i := unread i (x.pick_in pick)
      simp only [useful,nextOut,h,decide_true,↓reduceIte,before] at ran
      have held := And.intro (congrFun keys i) (congrFun slots i)
      refine ⟨u,out,.step pick live held ran side stored rest,ok,changed.join edits ?_,final_,side.1.trans same⟩
      intro j
      simp [Interval.selected,pick,eq_comm]
    · simp only [useful,nextOut,h,decide_false,↓reduceIte] at ran
      obtain ⟨u,out,rest,ok,edits,final_,same⟩ := ih valid pos keys slots unread
      refine ⟨u,out,.end_ h ran rest,ok,?_,?_,same⟩
      · simpa [Interval.selected,Interval.pick,Interval.next,h] using edits
      · simpa [Interval.consume,Interval.next,h] using final_

theorem history (valid : Valid v) (pos : Ready v x s) :
    ∃ u out, History outside v f p pol q w m v x s ds u out ∧ Valid u ∧
      Changes v u f (· ∈ x.selected ds) ∧ Ready u (x.consume ds) out ∧ s.Same out :=
  collect outside q get put f ds v valid pos rfl rfl (fun _ _ => rfl)

end Mutable

end ViveProofs.Libraries.BTree
