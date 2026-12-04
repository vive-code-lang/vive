-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Values
import ViveProofs.Renderer.Objects.Bulk.Path
import ViveProofs.Renderer.Objects.Bulk.Element

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable {p : Cycle c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

/-- The two changing slots are the counter and the scratch value loaded
    from the previous element. Every other slot agrees with its entry. -/
def Stable (p : Cycle c g) (s t : Slots) :=
  ∀ i, i ≠ p.temp → i ≠ p.cursor → s[i]? = t[i]?

theorem lap (h : j.Fits m) (width : j.width = g.width) (hit : k < j.count)
    (point : Reaches c (g.branch p.start) label) (at_ : Position p j s (j.index k)) :
    ∃ t, Path c base ⟨label,s,j.prefix m k⟩ ⟨p.back,t,j.prefix m (k+1)⟩ ∧
      Position p j t (j.index (k+1)) ∧ Stable p s t := by
  have branch := walk (base := base) (m := j.prefix m k) point at_.branch
  rw [if_pos (index_lt hit)] at branch
  have size := p.width.trans width.symm
  obtain ⟨d,item,rd,itemAt,image⟩ := step_read (mode := p.mode) (yes := p.store)
    (g := ⟨⟨g.src,Bulk.load g.index⟩,p.failRead⟩) p.printable p.plain h hit size
    (at_.index base) at_.input p.tempDirect p.tHome p.tKind at_.temp
  let loaded := s.set! p.temp (some d)
  have read : Path c base ⟨p.start,s,j.prefix m k⟩ ⟨p.store,loaded,j.prefix m k⟩ := by
    apply walk p.read
    simp only [Block.eval,← p.width,rd,Option.map,loaded]
  have next := at_.read d
  have wr := step_write (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
    p.printable p.plain h hit size (next.index base) next.output itemAt image
  have write : Path c base ⟨p.store,loaded,j.prefix m k⟩ ⟨p.inc,loaded,j.prefix m (k+1)⟩ := by
    apply walk p.write
    simp only [Block.eval,← p.width,loaded,wr,Option.map]
  let out := loaded.set! p.cursor (some (.number (j.index k+1)))
  have advance : Path c base ⟨p.inc,loaded,j.prefix m (k+1)⟩ ⟨p.back,out,j.prefix m (k+1)⟩ :=
    walk p.advance (next.advance (index_lt hit))
  refine ⟨out,Path.trans branch (read.trans (write.trans advance)),?_,?_⟩
  · rw [index_succ]
    exact next.next _
  · intro i ht hi
    simp [out,loaded,Array.set!_eq_setIfInBounds,Array.setIfInBounds,at_.temp,at_.live,Ne.symm ht,Ne.symm hi]

theorem laps (h : j.Fits m) (width : j.width = g.width) (at_ : Position p j s j.first)
    (k : Nat) (bounded : k ≤ j.count) :
    ∃ label t, Path c base ⟨g.header,s,m⟩ ⟨label,t,j.prefix m k⟩ ∧
      Reaches c (g.branch p.start) label ∧ Position p j t (j.index k) ∧ Stable p s t := by
  induction k with
  | zero =>
    rw [prefix_zero h,index_zero]
    exact ⟨_,_,⟨0,rfl⟩,.here p.first,at_,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨label,t,steps,point,pos,kept⟩ := ih (by omega)
    obtain ⟨u,last,pos,rest⟩ := lap h width (by omega) point pos
    exact ⟨_,u,steps.trans last,p.again,pos,fun i a b => (kept i a b).trans (rest i a b)⟩

/-- At the final branch the entire byte interval has moved, and the
    counter has the same value as the assignment in the shortcut. -/
theorem finish (h : j.Fits m) (width : j.width = g.width) (at_ : Position p j s j.first) :
    ∃ t, Path c base ⟨g.header,s,m⟩ ⟨g.finish,t,j.prefix m j.count⟩ ∧
      ∀ i, i ≠ p.temp → (s.set! p.cursor (some (.number j.stop)))[i]? = t[i]? := by
  obtain ⟨label,t,steps,point,pos,stable⟩ := laps (base := base) h width at_ j.count (Nat.le_refl _)
  rw [index_count h] at pos
  have final := walk (base := base) (m := j.prefix m j.count) point pos.branch
  rw [if_neg (show ¬j.stop < j.stop by simp [UInt64.lt_iff_toNat_lt])] at final
  refine ⟨t,steps.trans final,?_⟩
  intro i ht
  by_cases eq : i = p.cursor
  · subst i
    exact (at_.next j.stop).cursor.trans pos.cursor.symm
  · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,at_.live,Ne.symm eq] using stable i ht eq

end ViveProofs.Renderer.Objects.Bulk
