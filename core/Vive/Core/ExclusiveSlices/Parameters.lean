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
    r.args = d.args ∧ r.params = d.params := by
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
  cases h; exact ⟨rfl,rfl⟩

/-- All successful edit requests install one physical frame under the
    original checked handler. Consumers need not unfold its seven storage
    protocols to recover the handler or the common signature fields. -/
theorem edit_installed (done : editWorker n sourceName name d kind = .ok (v,r)) :
    ∃ item extra, d.args = item :: extra ∧ d.nativeLeaf = none ∧
      v = (residentWrapper n sourceName name d kind item extra).1.install d := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  rename_i item extra args
  split at done <;> try contradiction
  rename_i allowed
  have local_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
  split at done <;> try contradiction
  exact ⟨item,extra,args,by simpa using local_,(congrArg Prod.fst (Except.ok.inj done)).symm⟩

private theorem edit_regular (done : editWorker n sourceName name d kind = .ok (v,r)) : NoChildren v := by
  obtain ⟨_,_,_,_,rfl⟩ := edit_installed done
  cases kind <;> rfl

theorem discover_inv {read : Proc → α → Line → Result α} (run : discover ps init read = .ok out)
    (P : α → Prop) (start : P init)
    (advance : ∀ d ∈ ps, ∀ line ∈ d.body, ∀ seen next, P seen → read d seen line = .ok next → P next) : P out := by
  unfold discover at run
  simp only [bind_pure] at run
  refine forIn_inv run P start ?_
  intro d mem _ _ prev step
  obtain ⟨_,body,step⟩ := bind_ok step
  cases step
  rw [←Array.forIn_toList] at body
  refine forIn_inv body P prev ?_
  intro line belongs _ _ prior call
  obtain ⟨_,single,call⟩ := bind_ok call
  cases call
  exact advance d mem line (by simpa using belongs) _ _ prior (of_mapError single)

/-- The operation in the source inventory that caused this adapter to be built. -/
def Requested (ps : List Proc) (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String)
    (entry : Proc × Option ResidentCall) :=
  ∃ (d : Proc) (spelling : String) (callee : Proc) (kind : EditOwner),
    (d ∈ ps ∧ ∃ line ∈ d.body, ∃ target parent rest args,
      line.words = "edit.call" :: target :: parent :: rest ∧ nameArg target = .ok (spelling,args) ∧
      editOwner records d parent = kind) ∧
    scope.resolveCall d.layoutSite spelling = .ok callee ∧
    editWorker n spelling (editName stem spelling callee kind) callee kind = .ok entry

theorem editTargets_produced (done : editTargets records scope n stem ps = .ok (ids,edits)) :
    ∀ entry ∈ edits, Requested ps records scope n stem entry := by
  let produced (out : Editors) := ∀ entry ∈ out.2, Requested ps records scope n stem entry
  refine discover_inv done produced (by simp [produced]) ?_
  intro d mem line has seen next prev run
  simp only [editRequest,pure_bind] at run
  split at run <;> try {cases run;exact prev}
  obtain ⟨⟨spelling,args⟩,name,run⟩ := bind_ok run
  obtain ⟨callee,resolve,run⟩ := bind_ok run
  obtain ⟨old,ws⟩ := seen
  dsimp only at run
  split at run <;> try {cases run;exact prev}
  obtain ⟨v,made,run⟩ := bind_ok run
  cases run
  exact List.forall_mem_cons.mpr ⟨⟨d,spelling,callee,_,
    ⟨mem,line,has,_,_,_,args,by assumption,name,rfl⟩,resolve,made⟩,prev⟩

private theorem edit_all (done : editTargets records scope n stem ps = .ok (ids,edits)) :
    ∀ d ∈ edits, NoChildren d.1 := by
  rintro ⟨d,r⟩ found
  obtain ⟨_,_,_,_,_,_,made⟩ := editTargets_produced done _ found
  exact edit_regular made

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

private theorem optional (flag : Bool) (a b : Proc) (first : NoChildren a) (second : NoChildren b) :
    ∀ d ∈ (if flag then [a,b] else []), NoChildren d := by
  cases flag <;> simp [first,second]

set_option maxHeartbeats 1200000 in
private theorem group_all (done : lowerProc records scope ids edits n pairs bound d = .ok group) :
    group.worker.params = d.params ∧ ∀ q ∈ group.members, NoChildren q := by
  by_cases ready : NoChildren d
  · have h : (children d).isEmpty = true := ready
    simp only [lowerProc,pure_bind,h,↓reduceIte] at done
    split at done
    · contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    cases done
    refine ⟨rfl,?_⟩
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
    have marked : worker.params = d.params ∧ NoChildren worker := by
      split at hdr
      · obtain ⟨args,ps⟩ := generated (of_mapError hdr)
        exact ⟨ps,(regular_args args).mpr (by rfl)⟩
      · cases hdr; exact ⟨rfl,rfl⟩
    obtain ⟨windows,_,done⟩ := bind_ok done
    split at done
    · cases done
      simp only [Group.members,List.mem_singleton,forall_eq]
      exact marked
    · split at done <;> cases done
      all_goals
        simp only [Group.members,List.forall_mem_cons]
        refine ⟨marked.1,marked.2,by rfl,?_⟩
        first | refine ⟨by rfl,?_⟩ | skip
        exact optional _ _ _ (by rfl) (by rfl)

/-- A worker replacing an authored entry takes the same type parameters. -/
theorem worker_params (run : lowerProc records scope ids edits n pairs bound d = .ok group) :
    group.worker.params = d.params := (group_all run).1

theorem optionalHead {P : Proc → Prop} (flag : Bool) (op : Proc) (ops : List Proc)
    (head : P op) (rest : ∀ d ∈ ops, P d) :
    ∀ d ∈ (if flag then op :: ops else ops), P d := by
  split
  · exact List.forall_mem_cons.mpr ⟨head,rest⟩
  · exact rest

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
      exact (group_all made).2 d hit
    have edited : ∀ d ∈ edits.map Prod.fst, NoChildren d := by
      intro d inside
      obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp inside
      exact edit_all added pair mem
    cases done
    rw [List.forall_mem_append]
    refine ⟨optionalHead _ _ _ (by rfl) (retagged _ _ ?_),workers⟩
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
