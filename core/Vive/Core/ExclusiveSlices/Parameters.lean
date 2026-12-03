-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices
import Vive.Core.Result.Lists

/-! Every callable produced by exclusive-child lowering takes ordinary
    formals. Its first argument is the backing owner if it has children. -/
namespace Vive.Core.ExclusiveSlices
open Result

def NoChildren (d : Proc) := (children d).isEmpty = true

theorem regular_args {a b : Proc} (shape : a.args = b.args) : NoChildren a ↔ NoChildren b := by
  simp only [NoChildren,children,shape]

private theorem generated {d r : Proc} (h : ValueInputs.addGenerated d names = .ok r) :
    r.args = d.args := by
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
  cases h; rfl

set_option maxHeartbeats 1200000 in
private theorem edit_regular (done : editWorker n sourceName name d kind = .ok (v,r)) : NoChildren v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases kind <;> cases done <;> rfl

private def Edited (old : MProd EditTargets (List (Proc × Option ResidentCall))) :=
  ∀ d ∈ old.2, NoChildren d.1

private theorem edit_all (done : editTargets records scope n stem ps = .ok (ids,edits)) :
    ∀ d ∈ edits, NoChildren d.1 := by
  obtain ⟨⟨_,_⟩,loop,done⟩ := bind_ok done
  cases done
  apply forIn_inv loop Edited (by simp [Edited])
  intro proc _ a b prev run
  obtain ⟨state,inner,run⟩ := bind_ok run
  cases run
  simp only [← Array.forIn_toList] at inner
  apply forIn_inv inner Edited prev
  intro line _ a b prev run
  split at run <;> try {cases run;exact prev}
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok run
  obtain ⟨callee,_,run⟩ := bind_ok run
  split at run <;> try {cases run;exact prev}
  obtain ⟨⟨v,r⟩,produced,run⟩ := bind_ok run
  have regular : NoChildren v := by
    exact edit_regular (of_mapError produced)
  cases run
  exact List.forall_mem_cons.mpr ⟨regular,prev⟩

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

private theorem optional (flag : Bool) (a b : Proc) (first : NoChildren a) (second : NoChildren b) :
    ∀ d ∈ (if flag then [a,b] else []), NoChildren d := by
  cases flag <;> simp [first,second]

set_option maxHeartbeats 1200000 in
private theorem group_all (done : lowerProc records scope ids edits n pairs bound d = .ok group) :
    ∀ q ∈ group.members, NoChildren q := by
  by_cases ready : NoChildren d
  · have h : (children d).isEmpty = true := ready
    simp only [lowerProc,pure_bind,h,↓reduceIte] at done
    split at done
    · contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    cases done
    simp only [Group.members,List.mem_singleton,forall_eq]
    exact ready
  · have h : (children d).isEmpty = false := Bool.eq_false_iff.mpr ready
    unfold lowerProc at done
    dsimp only at done
    rw [h] at done
    have done := pass done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    have done := pass done
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done <;> try contradiction
    obtain ⟨spans,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done <;> try contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨worker,hdr,done⟩ := bind_ok done
    have marked : NoChildren worker := by
      split at hdr
      · exact (regular_args (generated hdr)).mpr (by rfl)
      · cases hdr; rfl
    obtain ⟨windows,_,done⟩ := bind_ok done
    split at done
    · cases done
      simp only [Group.members,List.mem_singleton,forall_eq]
      exact marked
    · split at done <;> cases done
      all_goals
        simp only [Group.members,List.forall_mem_cons]
        refine ⟨marked,by rfl,?_⟩
        first | refine ⟨by rfl,?_⟩ | skip
        exact optional _ _ _ (by rfl) (by rfl)

private theorem retagged (ops : List Proc) (ns : String) (h : ∀ d ∈ ops, NoChildren d) :
    ∀ d ∈ (if ns.isEmpty then ops else ops.map fun q =>
      if q.origin == "<mutslice>" then {q with origin := ns ++ "/<mutslice>"} else q), NoChildren d := by
  split
  · exact h
  · intro d mem
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
    split <;> exact h v hit

private theorem regular_of_none (d : Proc) (no : ∀ s ∈ d.args, ¬(element? s.ty).isSome) : NoChildren d := by
  unfold NoChildren children
  cases xs : d.args with
  | nil => rfl
  | cons s rest =>
    have h := no s (by simp [xs])
    simp [h]

theorem lower_noChildren (done : lower p hs ext pkg retain = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, NoChildren d := by
  simp only [lower,pure_bind] at done
  split at done
  · obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨⟨_,edits⟩,added,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨groups,run,done⟩ := bind_ok done
    have workers : ∀ d ∈ groups.flatMap Group.members, NoChildren d := by
      intro d inside
      obtain ⟨g,mem,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨_,_,made⟩ := mapM_produced run mem
      exact group_all (of_mapError made) d hit
    have edited : ∀ d ∈ edits.map Prod.fst, NoChildren d := by
      intro d inside
      obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp inside
      exact edit_all added pair mem
    cases done
    rw [List.forall_mem_append]
    refine ⟨retagged _ _ ?_,workers⟩
    simp only [List.forall_mem_cons,List.forall_mem_append]
    refine ⟨by rfl,?_,edited⟩
    split
    · simp only [List.mem_singleton,forall_eq]; rfl
    · simp
  · rename_i no
    cases done
    simp only [Bool.or_eq_true,List.any_eq_true,not_or,not_exists,not_and] at no
    exact fun d mem => regular_of_none d (no.1 d mem)

end Vive.Core.ExclusiveSlices
