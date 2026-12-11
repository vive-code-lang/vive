-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Working.Inputs
import Vive.Core.ExclusiveSlices.Generation

/-! The copy of a private binding excludes it from the exclusive child prefix, since child-typed locals are forbidden. -/
namespace Vive.Core.Check.Working
open Result ValueInputs

open ExclusiveSlices

private theorem ordinary {xs : List α} {test : α → Bool} (mem : x ∈ xs) (plain : ¬test x) :
    x ∈ xs.drop (xs.takeWhile test).length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : test y
    · rw [List.takeWhile_cons_of_pos h,List.length_cons,List.drop_succ_cons]
      rcases List.mem_cons.mp mem with rfl|mem
      · contradiction
      exact ih mem
    simpa [List.takeWhile_cons,h] using mem

private theorem retained (ok : Twins d) (plain : ¬d.locals.any (fun s => (element? s.ty).isSome)) (new_ : List Slot) :
    Registered {d with args := new_ ++ d.args.drop (children d).length} := by
  intro name in_
  obtain ⟨arg,src,rfl,t,copy,ty⟩ := ok _ in_
  have tail_ : arg ∈ d.args.drop (children d).length :=
    ordinary src (fun used => plain (List.any_eq_true.mpr ⟨t,copy,ty ▸ used⟩))
  exact List.mem_map_of_mem (List.mem_append_right _ tail_)

private theorem edit (done : editWorker n sourceName name d kind = .ok (v,r)) : Initial true v := by
  obtain ⟨_,_,_,_,rfl⟩ := edit_installed done
  exact Initial.plain rfl rfl

private theorem add (inputs : BoundInputs d q) (ok : Initial true d) : Initial true q := by
  cases inputs with
  | same => exact ok
  | copied run =>
    cases ok with
    | inl ok => exact .inl (generated run ok)
    | inr exceptional =>
      obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok run
      cases done
      exact .inr exceptional

private theorem group_registered (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Initial false d) : All true group.members := by
  cases group_origin run with
  | ordinary _ _ => exact List.forall_mem_singleton.mpr plain.promote
  | child f layout _ inputs =>
    simp only [All,Group.members,List.forall_mem_cons,List.forall_mem_map]
    have extend := add inputs
    refine ⟨extend ?_,fun _ _ => Initial.plain rfl rfl⟩
    exact plain.imp_left (fun h => retained h layout.locals (f.head n))

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : All false p.procs) : All true q.procs := by
  exact generation done (fun d hit => (input d hit).promote) (fun made => Initial.plain made.values made.staged)
    (fun _ _ run => edit run) (fun mem run => group_registered run (input _ mem))

end Vive.Core.Check.Working
