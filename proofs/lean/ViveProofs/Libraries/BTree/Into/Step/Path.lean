-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Take

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Step

open Reader

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Cursor}
    {b : Bool} (g : Layout p q b) (ok : Consuming v s x) (active : x.live)
include g ok active

omit g in
private theorem position : x.cut b = (zone v b).at_ (x.rank b) := by
  have low : x.cut b ≤ v.n := by
    cases b
    · exact Nat.le_trans ok.items.lo ok.items.hi
    · exact ok.items.hi
  simpa [Region.at_] using (Traversal.live low (Range.visit_eq ok.items.hi active b)).2

private theorem advance (t : Tape) (ready : (zone v b).Ready t (x.cut b)) (ch : (zone v b).Changed (s.side b) t)
    (u : Bank) : PC p pol q m v x s b 17 (walking v x s b t u) := by
  let h := zone v b
  let i := x.rank b
  have here : i < h.v.n := by simpa [h] using Range.inside (back:=b) ok.items.hi active
  rw [position (b:=b) ok active] at ready
  obtain ⟨_,out,ran,valid,changed⟩ := Advance.worker (pol:=pol) (m:=m) g.advance h t ready here
  have eq : h.past i = (x.next b).cut b := by
    cases b <;> simp [h,i,zone,Region.past,past,Interval.next,Interval.cut,Interval.rank,active]
  rw [eq] at valid
  simp only [Advance.args,h,zone_arena,zone_dir] at ran
  refine At.call g.take (g.body.site 17) (fun a => ((a.set 12 out.path.slot).set (depthSlot b) (reg out.used)).set 9 (reg (v.slot i)))
    ran (by cases b <;> rfl) (Resident.restore_three (by cases b <;> rfl)) ?_
  refine At.clear (g.body.site 23) 5 (by cases b <;> rfl) ?_
  exact At.rebase (consume g ok active out valid (ch.trans changed)) (by cases b <;> rfl)

variable (fit : Fits v z)
include fit

private theorem prime (blank : (s.side b).used = (zone v b).floor) (first_ : x.cut b = start v b) (u : Bank) :
    PC p pol q m v x s b 15 (walking v x s b (s.side b) u) := by
  let h := zone v b
  let t := s.side b
  have width : t.path.size = v.links.size := ok.same.size
  have empty : h.Ready t (h.rest 0 v.n) := by
    refine ⟨width.symm ▸ fit.path,by rw [width]; exact (zone_cap v b).2,?_⟩
    change Stack h.v h.r _ _ _ (s.side b).used _
    rw [blank]
    have base : h.rest 0 v.n = limit h.v h.r := by simp [Region.rest,h,limit]
    rw [base]
    exact .empty (zone_cap v b).1
  have capacity (lt : 0 < v.n) : h.space t z := by
    change (s.side b).used+2*z ≤ _
    rw [blank]
    exact fit.room lt b
  have tree : Tree h.v v.root 0 v.n z ∨ (v.root=0 ∧ 0=v.n) := by simpa [h] using from_root fit.tree
  obtain ⟨_,out,ran,valid,changed⟩ := Spine.worker (pol:=pol) (m:=m) g.spine h t tree empty capacity
  have ready : h.Ready out (x.cut b) := by simpa [first_,start,Region.first,h] using valid
  simp only [Spine.args,h,zone_arena,zone_dir] at ran
  refine At.set (g.body.site 15) v.root.toUInt64 (by cases b <;> rfl) ?_
  refine At.call g.open_ (g.body.site 16) (fun a => (a.set 12 out.path.slot).set (depthSlot b) (reg out.used))
    ran (by cases b <;> rfl) (restore_pair (by cases b <;> rfl)) ?_
  exact At.rebase (advance g ok active out ready changed) (by cases b <;> rfl)

omit g fit ok active in
private theorem classify (x_ : Track v b t k) :
    (t.used = (zone v b).floor ∧ k = start v b) ∨ (zone v b).Ready t k := by
  cases x_ with
  | cold eq => exact .inl ⟨eq,rfl⟩
  | warm valid => exact .inr valid

def dispatch (v : Arena) (x : Interval) (s : Cursor) (b : Bool) (u : Bank) :=
  (walking v x s b (s.side b) u).set 6 (reg (zone v b).floor)

theorem path (u : Bank) : PC p pol q m v x s b 14 (dispatch v x s b u) := by
  have cap := zone_cap v b
  have width := fit.path
  have track := ok.track b
  have depth := track.depth
  refine Resident.testEq (i:=(s.side b).used) (j:=(zone v b).floor) (g.body.site 14) (by cases b <;> rfl) rfl (by omega) (by omega) ?_ ?_
  · intro same
    rcases classify track with ⟨low,first_⟩|ready
    · exact At.rebase (prime g ok active fit low first_) (by cases b <;> rfl)
    · have end_ := ready.stack.at_floor.mp same
      have ahead_ := ahead v (dir b) (Range.inside (back:=b) ok.items.hi active)
      rw [position (b:=b) ok active] at end_
      exact (ahead_ (by simpa [Region.at_] using end_)).elim
  · intro other
    rcases classify track with ⟨eq,_⟩|ready
    · contradiction
    · exact At.rebase (advance g ok active _ ready .refl) (by cases b <;> rfl)

end Step

end Into

end ViveProofs.Libraries.BTree
