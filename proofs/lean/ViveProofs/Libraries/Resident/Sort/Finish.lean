-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Quick
import ViveProofs.Libraries.IndexedSort.Workers.Sort

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

abbrev PC (_g : Layout p q) (pol : RunPolicy) := At p pol q 13

def result (w : Window) (xs : Storage) (m : Memory) := post w m w.childArgs 0 w.n xs

def prepared (w : Window) (xs : Storage) (s : Bank) :=
  (((w.child xs s).set 6 none).set 8 (reg w.n)).put 12 1

theorem returned (site : q.code[pc]? = some (.ret true)) (fields : Prefix (w.childArgs ys) (packed 13 s))
    (live : w.Valid ys) (edits : Edits 0 w.n (w.read xs) (w.read ys)) (ordered : Sorted w.order (w.read ys) w.n) :
    At p pol q 13 pc m s (result w xs m) :=
  At.finish site (w.childArgs ys) fields ⟨ys,rfl,rfl,live,by simp,edits,fun _ i j _ le high => ordered i j le high⟩

theorem refused (g : Layout p q) (fields : Prefix (w.childArgs ys) (packed 13 s))
    (live : w.Valid ys) (edits : Edits 0 w.n (w.read xs) (w.read ys)) (may : w.mayRefuse) :
    PC g pol 24 m s (result w xs m) :=
  At.finish (g.body.site 24) (w.childArgs ys) fields ⟨ys,rfl,rfl,live,fun _ => may,.refused edits⟩

theorem before (h : At p pol q 13 pc m s (result w ys m)) (moves : Edits 0 w.n (w.read xs) (w.read ys)) :
    At p pol q 13 pc m s (result w xs m) := by
  apply h.weaken
  rintro ok out t ⟨zs,mem,fields,live,deny,done⟩
  exact ⟨zs,mem,fields,live,deny,done.before moves⟩

namespace Finish

private def args (w : Window) (xs : Storage) (b : Bank) :=
  ((w.child xs b).set 8 (reg w.n)).put 9 0

private def count (w : Window) (xs : Storage) (width d : Nat) (b : Bank) :=
  ((args w xs b).set 10 (reg width)).set 11 (reg d)

variable {w : Window} (g : Layout p q) (a : g.engine.Accepts w) (ready : w.Valid xs)

include a ready in
private theorem budget {width d : Nat} (size : width < UInt64.size) (same : d + depth width = depth w.n) (b : Bank) :
    PC g pol 17 m (count w xs width d b) (result w xs m) := by
  refine At.lt (g.body.site 17) (i := 1) (by decide) size rfl rfl ?_ ?_
  · intro next
    rw [depth_halve next] at same
    have ok : d+2+depth (width/2) = depth w.n := by omega
    refine At.compute (g.body.site 18) 10 (half size) rfl ?_
    refine At.compute (g.body.site 19) 11 (add d 2) rfl (At.jump (g.body.site 20) ?_)
    exact At.rebase (budget (by omega) ok) rfl
  · intro small
    rw [depth_small (by omega),Nat.add_zero] at same
    subst d
    have fits := Nat.lt_of_le_of_lt (depth_bound w.sized) (show 126 < UInt64.size by decide)
    have quick := Quick.run (pol := pol) (m := m) g a fits ready (lo := 0) (hi := w.n) ⟨Nat.zero_le _,Nat.le_refl _⟩ (by decide)
    refine resumeData (w := w) g.quick (g.body.site 21) quick rfl (fun _ => rfl) ?_
    rintro ok ys ⟨live,may,out⟩
    cases ok with
    | true => exact returned (g.body.site 22) rfl live out.edits (out.sorted rfl).all
    | false => exact refused g rfl live out.edits (may rfl)
termination_by width
decreasing_by omega

include a ready in
private theorem start (b : Bank) : PC g pol 15 m (args w xs b) (result w xs m) := by
  refine At.write (g.body.site 15) 10 w.n.toUInt64 rfl ?_
  refine At.write (g.body.site 16) 11 0 rfl ?_
  exact At.rebase (budget g a ready w.sized (Nat.zero_add _)) rfl

include a ready in
/-- Start the preliminary insertion pass. If its repair allowance
    runs out, compute the quicksort depth from the whole window. -/
theorem run (b : Bank) : PC g pol 12 m (prepared w xs b) (result w xs m) := by
  obtain ⟨_,st,ys,ran,live,deny,probe⟩ :=
    Insertion.pass (lo := 0) g.engine a (Nat.zero_le _) (Nat.le_refl _) (by decide) ready true
  refine At.write (g.body.site 12) 9 0 rfl ?_
  refine At.call g.engine.insertion (g.body.site 13) (fun s => (s.set 0 (w.root ys)).set 6 st.signal)
    ran rfl (by exact Nat.le_refl 8) (restore_pair (by simp) (by simp) rfl) ?_
  cases st with
  | refused => exact refused g rfl live probe.edits (deny rfl)
  | complete =>
    refine At.test (g.body.site 14) true rfl ?_
    exact returned (g.body.site 22) rfl live probe.edits (probe.sorted rfl).all
  | stopped =>
    refine At.test (g.body.site 14) false rfl (before ?_ probe.edits)
    exact At.rebase (start g a live) rfl

end Finish

end Unstable

end ViveProofs.Libraries.Resident
