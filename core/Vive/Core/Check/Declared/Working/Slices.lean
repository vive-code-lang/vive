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
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases kind <;> cases done <;> exact Initial.plain rfl rfl

private theorem add (ok : Initial true d) (run : atSource site (ValueInputs.addGenerated d names) = .ok q) :
    Initial true q := by
  have used := of_mapError run
  cases ok with
  | inl ok => exact .inl (generated used ok)
  | inr exceptional =>
    obtain ⟨⟨_,_⟩,_,used⟩ := bind_ok used
    cases used
    exact .inr exceptional

private theorem guard_ {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : ¬c ∧ next = .ok v := by
  split at done <;> first | contradiction | exact ⟨by assumption,done⟩

private theorem optional (flag : Bool) (a b : Proc) (first : Initial true a) (second : Initial true b) :
    All true (if flag then [a,b] else []) := by
  cases flag <;> simp [All,first,second]

set_option maxHeartbeats 1200000 in
private theorem group_registered (run : lowerProc records scope ids edits n pairs bound d = .ok group)
    (plain : Initial false d) : All true group.members := by
  simp only [lowerProc,pure_bind] at run
  obtain ⟨no,run⟩ := guard_ run
  have keep (xs) : Initial true {d with args := xs ++ d.args.drop (children d).length} :=
    plain.imp_left (fun h => retained h (by simp only [Bool.or_eq_true,not_or] at no; exact no.2) xs)
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    simp only [All,Group.members,List.mem_singleton,forall_eq]
    exact plain.promote
  have run := (guard_ run).2
  split at run <;> try contradiction
  obtain ⟨spans,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨worker,hdr,run⟩ := bind_ok run
  have first : Initial true worker := by
    split at hdr
    · apply add _ hdr
      exact keep _
    · cases hdr
      exact keep _
  obtain ⟨windows,_,run⟩ := bind_ok run
  split at run
  · cases run
    simp only [All,Group.members,List.mem_singleton,forall_eq]
    exact first
  split at run <;> cases run
  all_goals
    simp only [All,Group.members,List.forall_mem_cons]
    refine ⟨first,?_,?_⟩
    · exact Initial.plain rfl rfl
    first | refine ⟨Initial.plain rfl rfl,?_⟩ | skip
    exact optional _ _ _ (Initial.plain rfl rfl) (Initial.plain rfl rfl)

theorem slices (done : lower p [] [] "" = .ok (q,ws,a,rs)) (input : All false p.procs) : All true q.procs := by
  exact generation done (fun d hit => (input d hit).promote) (fun made => Initial.plain made.values made.staged)
    (fun _ _ run => edit run) (fun mem run => group_registered run (input _ mem))

end Vive.Core.Check.Working
