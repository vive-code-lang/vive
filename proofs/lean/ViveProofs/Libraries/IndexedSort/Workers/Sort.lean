-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Quick
import ViveProofs.Libraries.IndexedSort.Workers.Reverse

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

section

def depth (width : Nat) := 2*width.log2

theorem depth_bound (size : n < UInt64.size) : depth n ≤ 126 := by
  by_cases empty : n = 0
  · subst n; simp [depth]
  have lt := (Nat.log2_lt (k := 64) empty).mpr size
  unfold depth
  omega

theorem depth_halve (more : 1 < width) : depth width = 2 + depth (width/2) := by
  unfold depth
  rw [Nat.log2,if_pos (by omega)]
  omega

theorem depth_small (small : width ≤ 1) : depth width = 0 := by
  unfold depth
  rw [Nat.log2,if_neg (by omega)]

theorem View.safeFirst {v : View α} (whole : v.whole) : v.pos 1 < UInt64.size := by
  rw [View.position whole]
  decide

theorem View.band (v : View α) : Band v 0 v.n := ⟨Nat.zero_le _,Nat.le_refl _⟩

namespace Finish

def args (v : View α) (b : Bank) := (Reverse.args v b).set 2 (reg (v.pos 0))

def state (v : View α) (b : Bank) := ((args v b).put 14 1).set 10 none

private def count (v : View α) (width d : Nat) (b : Bank) :=
  ((args v b).set 11 (reg width)).set 12 (reg d)

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v)
  (whole : v.whole) (large : 1 < v.n) (ready : v.ready m)
  (edits : Edits 0 v.n (v.read initial) (v.read m))

include a whole large ready edits in
private theorem budget {width d : Nat} (size : width < UInt64.size) (same : d + depth width = depth v.n) (b : Bank) :
    PC g pol 25 m (count v width d b) (ResultView v initial) := by
  refine At.lt (g.sort.site 25) (i := 1) (by decide) size rfl rfl ?_ ?_
  · intro next
    rw [depth_halve next] at same
    have ok : d+2+depth (width/2) = depth v.n := by omega
    refine At.compute (g.sort.site 26) 11 (half size) rfl ?_
    refine At.compute (g.sort.site 27) 12 (add d 2) rfl (At.jump (g.sort.site 28) ?_)
    exact At.rebase (budget (by omega) ok) rfl
  · intro small
    rw [depth_small (by omega),Nat.add_zero] at same
    subst d
    have fits := Nat.lt_of_le_of_lt (depth_bound v.sized) (show 126 < UInt64.size by decide)
    have quick := Quick.run g a fits ready v.band (View.safeFirst whole)
    refine At.resume g.h.quick (g.sort.site 29) quick rfl ?_
    intro tag t live allow result
    have spec := Complete.of_large large (result.before edits)
    cases tag with
    | true => exact At.finish (g.sort.site 30) v.input rfl ⟨rfl,live,allow,spec⟩
    | false => exact At.finish (g.sort.site 31) v.input rfl ⟨rfl,live,allow,spec⟩
termination_by width
decreasing_by omega

include a whole large ready edits in
private theorem start (b : Bank) : PC g pol 23 m (args v b) (ResultView v initial) := by
  refine At.compute (g.sort.site 23) 11 (congrArg Nat.toUInt64 (View.position whole v.n)) rfl ?_
  refine At.write (g.sort.site 24) 12 0 rfl ?_
  exact At.rebase (budget g a whole large ready edits v.sized (Nat.zero_add _)) rfl

include a whole large ready in
/-- The pass reports its used credit and all partial edits on a
    declined comparison, a late refusal or a handoff to introsort. -/
theorem run (b : Bank) : PC g pol 21 m (state v b) (ResultView v m) := by
  obtain ⟨fuel,st,t,ran,live,allow,probe⟩ := g.insertRange a v.band ready (View.safeFirst whole) true
  refine At.call g.h.insertion (g.sort.site 21) (·.set 10 st.signal) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases st with
  | refused => exact At.finish (g.sort.site 31) v.input rfl ⟨rfl,live,fun _ => allow rfl,.refused large probe.edits.moves⟩
  | complete =>
    refine At.test (g.sort.site 22) true rfl ?_
    exact At.finish (g.sort.site 30) v.input rfl ⟨rfl,live,by simp,.success probe.edits.moves (probe.sorted rfl).all⟩
  | stopped =>
    refine At.test (g.sort.site 22) false rfl ?_
    exact At.rebase (start g a whole large live probe.edits) rfl

end Finish

end

section

private def state (v : View α) (b : Bank) := (((Finish.state v b).put 13 0).set 3 none).set 4 none

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v) (whole : v.whole) (ready : v.ready m)

include a whole ready in
private theorem short (b : Bank) : PC g pol 5 m (state v b) (ResultView v m) := by
  obtain ⟨fuel,st,t,ran,live,allow,probe⟩ := g.insertRange a v.band ready (View.safeFirst whole) false
  refine At.call g.h.insertion (g.sort.site 5) (·.set 3 st.signal) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases st with
  | complete => exact At.finish (g.sort.site 6) v.input rfl ⟨rfl,live,by simp,.success probe.edits.moves (probe.sorted rfl).all⟩
  | stopped => have := probe.stopped rfl; contradiction
  | refused =>
    have big : 1 < v.n := by
      by_cases few : v.n ≤ 1
      · have := probe.small few; contradiction
      · omega
    exact At.finish (g.sort.site 31) v.input rfl ⟨rfl,live,fun _ => allow rfl,.refused big probe.edits.moves⟩

include a whole ready in
private theorem inspect (large : 1 < v.n) (b : Bank) :
    PC g pol 7 m (state v b) (ResultView v m) := by
  obtain ⟨fuel,_,_,_,ran,way,rfl,rfl,rfl,order⟩ := Direction.run g a ready whole (by omega)
  refine At.call g.h.direction (g.sort.site 7) (fun s => s.set 4 (way.bind (word ∘ Direction.code))) ran rfl
    (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  cases way with
  | none => exact At.finish (g.sort.site 31) v.input rfl ⟨rfl,ready,fun _ => order,.refused large .same⟩
  | some code =>
    cases code with
    | ascending =>
      refine At.test (g.sort.site 8) true rfl ?_
      exact At.finish (g.sort.site 9) v.input rfl ⟨rfl,ready,by simp,.success .same order⟩
    | descending =>
      refine At.test (g.sort.site 8) false rfl ?_
      refine At.test (g.sort.site 10) true rfl ?_
      exact At.rebase (Reverse.run g a whole large order ready) rfl
    | mixed =>
      refine At.test (g.sort.site 8) false rfl ?_
      refine At.test (g.sort.site 10) false rfl ?_
      exact At.rebase (Finish.run g a whole large ready) rfl

include a whole ready in
private theorem enter (b : Bank) : PC g pol 4 m (state v b) (ResultView v m) := by
  obtain ⟨fuel,ran⟩ := Credit.small (pol := pol) (m := m) (i := v.pos v.n) g v.limit
  refine At.call g.h.leaf (g.sort.site 4) id ran rfl (by exact Nat.le_refl 1) (restore_keep rfl) ?_
  by_cases few : v.pos v.n ≤ 16
  · rw [decide_eq_true few,if_pos rfl]
    exact short g a whole ready b
  · rw [decide_eq_false few,if_neg (by decide)]
    rw [View.position whole] at few
    exact inspect g a whole ready (by omega) b

include a whole ready in
/-- The actual entry uses insertion, direction detection, reversal, a
    bounded repair pass and depth-limited three-way partitioning with
    a heap fallback. Every run terminates. Both outcomes permute the
    entire input and success gives nondecreasing keys. -/
theorem Kernel.run : Produces p pol (Machine.frame q v.input) m (ResultView v m) := by
  refine Produces.start g.sort (n := 15) (s := Bank.empty.set 0 v.slot) ?_ rfl
  refine At.write (g.sort.site 0) 13 0 rfl ?_
  refine At.write (g.sort.site 1) 14 1 rfl ?_
  refine At.compute (g.sort.site 2) 1 (View.endpoint whole).symm rfl ?_
  refine At.compute (g.sort.site 3) 2 (View.zero whole).symm rfl ?_
  exact At.rebase (enter g a whole ready) rfl

/-- Any completed run, regardless of fuel, observes the proved outcome. -/
theorem Produces.observed (h : Produces p pol f m P)
    (actual : Machine.exec p pol fuel f [] m = .ok (stop,t)) :
    ∃ ok out slots, stop = .returned ok slots ∧ Prefix out slots ∧ P ok out t := by
  obtain ⟨n,ok,out,last,⟨slots,run_,pref⟩,post⟩ := h
  have eq := (Library.more actual (Nat.le_max_left fuel n)).symm.trans (Library.more run_ (Nat.le_max_right fuel n))
  obtain ⟨res,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  exact ⟨ok,out,slots,res,pref,post⟩

end

end ViveProofs.Libraries.IndexedSort
