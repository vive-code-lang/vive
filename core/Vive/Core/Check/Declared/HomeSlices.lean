-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeInputs
import Vive.Core.ExclusiveSlices.Generation

/-! Exclusive workers are assembled from ordinary source slots and fresh
    bounds, cursors and views before physical field homes are allocated. -/
namespace Vive.Core.Check.Homes
open Result ExclusiveSlices

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) (plain : Clean d) : Clean v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  rename_i item extra args
  have hi := plain.1
  rw [args,free_cons] at hi
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases kind <;> cases done <;> simp [Clean,hi] <;> repeat' first | exact hi.1 | rfl | constructor

private theorem fresh {d q : Proc} (run : atSource site (ValueInputs.addGenerated d names) = .ok q)
    (plain : Clean d) : Clean q := copy (of_mapError run) plain

private theorem optional (flag : Bool) (a b : Proc) (first : Clean a) (second : Clean b) :
    Clear (if flag then [a,b] else []) := by
  cases flag <;> simp [Clear,first,second]

@[simp] private theorem flat (f : α → List Slot) (xs : List α) : Free (xs.flatMap f) ↔ ∀ a ∈ xs, Free (f a) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

set_option maxHeartbeats 1200000 in
private theorem group_plain (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Clean d) : Clear group.members := by
  have ordinary := plain.1.drop (children d).length
  simp only [lowerProc,pure_bind] at run
  have run := pass run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    simp only [Clear,Group.members,List.mem_singleton,forall_eq]
    exact plain
  have run := pass run
  split at run <;> try contradiction
  obtain ⟨spans,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨worker,hdr,run⟩ := bind_ok run
  have first : Clean worker := by
    split at hdr
    · apply fresh hdr
      simp [Clean,ordinary,plain.2] <;> repeat' first | rfl | constructor | intro
    · cases hdr
      simp [Clean,ordinary,plain.2] <;> repeat' first | rfl | constructor | intro
  obtain ⟨windows,_,run⟩ := bind_ok run
  split at run
  · cases run
    simp only [Clear,Group.members,List.mem_singleton,forall_eq]
    exact first
  split at run <;> cases run
  all_goals
    simp only [Clear,Group.members,List.forall_mem_cons]
    refine ⟨first,?_,?_⟩
    · simp [Clean,ordinary] <;> repeat' first | rfl | constructor | intro
    first | refine ⟨by simp [Clean,ordinary] <;> repeat' first | rfl | constructor | intro,?_⟩ | skip
    apply optional
    all_goals simp [Clean,ordinary] <;> repeat' first | rfl | constructor | intro

private theorem every {xs : List Slot} (ok : xs.all (·.placeHome.isNone)) : Free xs := by
  simpa only [Free,List.all_eq_true,Option.isNone_iff_eq_none] using ok

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : Clear p.procs) : Clear q.procs := by
  exact generation done input (fun made => ⟨every made.2.2.1,every made.2.2.2⟩)
    (fun bind_ inside run => edit run (installed input bind_ _ inside))
    (fun mem run => group_plain run (input _ mem))

end Vive.Core.Check.Homes
