-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeInputs
import Vive.Core.ExclusiveSlices.Generation

/-! Exclusive workers are assembled from ordinary source slots and fresh
    bounds, cursors and views before physical field homes are allocated. -/
namespace Vive.Core.Check.Homes
open Result ExclusiveSlices

private theorem every {xs : List Slot} (ok : xs.all (·.placeHome.isNone)) : Free xs := by
  simpa only [Free,List.all_eq_true,Option.isNone_iff_eq_none] using ok

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) (plain : Clean d) : Clean v := by
  obtain ⟨item,extra,args,_,rfl⟩ := edit_installed done
  have hi := plain.1
  rw [args,free_cons] at hi
  cases kind <;> simp [Clean,Wrapper.install,residentWrapper,hi] <;>
    repeat' first | exact hi.1 | exact every rfl | rfl | constructor

@[simp] private theorem flat (f : α → List Slot) (xs : List α) : Free (xs.flatMap f) ↔ ∀ a ∈ xs, Free (f a) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem bounds (inputs : BoundInputs d v) (clean : Clean d) : Clean v := by
  cases inputs with
  | same => exact clean
  | copied run => exact copy run clean

private theorem group_plain (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Clean d) : Clear group.members := by
  cases group_origin run with
  | ordinary _ _ => exact List.forall_mem_singleton.mpr plain
  | child _ _ _ inputs =>
    have ordinary := plain.1.drop (children d).length
    simp only [Clear,Group.members,List.forall_mem_cons,List.forall_mem_map]
    have extend := bounds inputs
    refine ⟨extend ?_,?_⟩
    · simp [Clean,ChildFrame.worker,ChildFrame.head,liveSlot,ordinary,plain.2]
    intro k _
    rcases k with (op | op) <;> cases op <;> simp [Clean,Wrapper.install,ChildFrame.wrapper,liveSlot,ordinary]

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : Clear p.procs) : Clear q.procs := by
  exact generation done input (fun made => ⟨every made.args,every made.locals⟩)
    (fun bind_ inside run => edit run (installed input bind_ _ inside))
    (fun mem run => group_plain run (input _ mem))

end Vive.Core.Check.Homes
