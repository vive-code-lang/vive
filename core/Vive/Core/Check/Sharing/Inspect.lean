-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.BankPlan
import Vive.Core.Check.Sharing.Guarded
import Vive.Core.Check.Frames

/-! Each previously inspected argument supplies the certificate
    for a later use of the same formal, including another caller. -/
namespace Vive.Core.ScalarInputs
open Result Typing

private def Established (p : Checked) (key : Formal) :=
  ∀ q, p.findProc? key.1 = some q → ReadPlan p key

private theorem required (good : acceptsReadOnly p p.proceduresByName[n]! i (.indexed p)) : Established p (n,i) := by
  intro q found
  have byName : p.proceduresByName[n]? = some q := (Contracts.indexed _ _).trans found
  simp only [getElem!_def,byName] at good
  have eq := (findDecl?_member found).2
  change q.decl.name = n at eq
  rw [←eq]
  apply accepts_plan (by rw [eq]; exact found) (indexed_lookup p)
  simpa using good

private theorem maintaining {step : α → β → Result (ForInStep β)} {xs : List α}
    (P : β → Prop) (Q : α → Prop) (done : forIn xs init step = .ok out) (start : P init)
    (one : ∀ x prev ack, P prev → step x prev = .ok ack → ∃ next, ack = .yield next ∧ P next ∧ Q x) :
    P out ∧ ∀ x ∈ xs, Q x := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil] at done
    cases done
    exact ⟨start,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨ack,h,done⟩ := bind_ok done
    obtain ⟨_,rfl,ok,spec⟩ := one _ _ _ start h
    obtain ⟨final_,later⟩ := ih done ok
    exact ⟨final_,List.forall_mem_cons.mpr ⟨spec,later⟩⟩

private abbrev State := MProd (Std.HashSet BankEffects.Formal) (Std.HashSet Formal)

private def Known (p : Checked) (state : State) :=
  (∀ key ∈ state.2, Established p key) ∧ BankEffects.Closed p state.1

private theorem remember (old : Known p ⟨shared,seen⟩) (ok : Established p key) :
    Known p ⟨shared,seen.insert key⟩ := by
  refine ⟨?_,old.2⟩
  intro i h
  rcases Std.HashSet.mem_insert.mp h with same | mem
  · exact eq_of_beq same ▸ ok
  exact old.1 _ mem

private def Required (p : Checked) (caller : Proc) (inst : ProcInstance) (arg : ActualCheck) :=
  match arg.use with
  | .shareBank => BankEffects.needsSelection p caller inst.types = false → BankEffects.Plan p (inst,arg.position)
  | .copyField =>
    let target := p.proceduresByName[inst.name]!
    arg.position ∈ target.decl.requiredReadOnly ∨ StorageInputs.ReadPlan (.indexed p) target arg.position
  | .readValue => Established p (inst.name,arg.position)

private def Site (p : Checked) (caller : Proc) (slots : Array Slot) (first : Nat) (c : CandidateCall) :=
  ∀ arg ∈ candidateArguments slots first c.args c.distinct, Required p caller c.target arg

private def Each (p : Checked) (pair : CheckedProc × Proc) :=
  let first := pair.2.slotCount
  let q := pair.1
  ∀ call ∈ candidateCalls q first, Site p q.decl (ValueInputs.bodyScope q.decl).slots.toArray first call

private theorem inspected (ok : checkCalls p sources = .ok ()) :
    ∀ pair ∈ p.procs.zip sources, Each p pair := by
  unfold checkCalls at ok
  simp only [bind_pure] at ok
  obtain ⟨_,outer,_⟩ := bind_ok ok
  exact (maintaining (Known p) (Each p) outer (by simp [Known,BankEffects.Closed]) (by
    rintro ⟨q,src⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateCalls q src.slotCount).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Each,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,calls,h⟩ := bind_ok h
    cases h
    let slots := (ValueInputs.bodyScope q.decl).slots.toArray
    let first := src.slotCount
    refine ⟨_,rfl,maintaining (Known p) (Site p q.decl slots first) calls initial ?_⟩
    rintro ⟨pc,inst,args,distinct⟩ ⟨shared,seen⟩ state initial h
    by_cases empty : (candidateArguments (ValueInputs.bodyScope q.decl).slots.toArray src.slotCount args distinct).isEmpty <;>
      simp only [empty,if_true,if_false,pure_bind] at h
    · cases h
      exact ⟨_,rfl,initial,by simp [Site,slots,first,List.isEmpty_iff.mp empty]⟩
    obtain ⟨_,args,h⟩ := bind_ok h
    cases h
    refine ⟨_,rfl,maintaining (Known p) (Required p q.decl inst) args initial ?_⟩
    rintro ⟨slot,i,k⟩ ⟨shared,seen⟩ state initial h
    cases k <;> simp only [Required] at h ⊢
    · split at h
      · rename_i defer
        cases h
        exact ⟨_,rfl,initial,fun known => Bool.noConfusion (defer.symm.trans known)⟩
      split at h
      · rename_i cached
        cases h
        exact ⟨_,rfl,initial,fun _ => ⟨shared,Std.HashSet.mem_iff_contains.mpr cached,initial.2⟩⟩
      obtain ⟨_,trace,h⟩ := bind_ok h
      obtain ⟨_,insert,h⟩ := bind_ok h
      cases h
      have found := of_mapError (of_mapError trace)
      obtain ⟨closed,plan⟩ := initial.2.extend found insert
      exact ⟨_,rfl,⟨initial.1,closed⟩,fun _ => plan⟩
    · split at h <;> try contradiction
      rename_i requested
      cases h
      refine ⟨_,rfl,initial,?_⟩
      simp only [StorageInputs.acceptsCopy,Bool.or_eq_true,List.contains_iff_mem,
        Bool.and_eq_true,Option.isNone_iff_eq_none] at requested
      exact requested.imp_right fun ok => StorageInputs.reviewed ok.2
    split at h
    · rename_i cached
      cases h
      exact ⟨_,rfl,initial,initial.1 _ (Std.HashSet.mem_iff_contains.mpr cached)⟩
    split at h <;> try contradiction
    rename_i allowed
    cases h
    have fresh := required allowed
    exact ⟨_,rfl,remember initial fresh,fresh⟩)).2

theorem repeated_candidate (hit : q.code[(pc : Nat)]? = some (.step (.call n ts args ws) y z))
    (repeated : ¬args.Nodup) :
    ({pc,target:=⟨n,ts⟩,args} : CandidateCall) ∈ candidateCalls q first := by
  exact List.mem_filterMap.mpr ⟨(.step (.call n ts args ws) y z,pc),
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),by simp [repeated]⟩

/-- Each repeated actual checks either the auxiliary bank of its view or
    preservation of the value at this formal position. -/
theorem repeated_plan (p : Checked) (scan : checkCalls p sources = .ok ())
    (len : p.procs.length = sources.length) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call name ts args ws) y z))
    (pos : (slot,index) ∈ args.zipIdx) (many : 1 < args.count slot) :
    if ((env p q.decl {}).ty slot).isView then
      BankEffects.needsSelection p q.decl ts = false → BankEffects.Plan p (⟨name,ts⟩,index)
    else ∀ f, p.findProc? name = some f → ReadPlan p (name,index) := by
  rw [←List.map_fst_zip (Nat.le_of_eq len)] at member
  obtain ⟨⟨q,src⟩,mem,rfl⟩ := List.mem_map.mp member
  have again : ¬args.Nodup := fun h => Nat.not_lt_of_ge (Vive.Analysis.ListCounts.nodup_iff.mp h slot) many
  have selected := inspected scan (q,src) mem _ (repeated_candidate hit again)
  let ty := ((ValueInputs.bodyScope q.decl).slots.toArray[slot]!).ty
  have plan := selected ⟨slot,index,if ty.isView then .shareBank else .readValue⟩
    (by
      simp only [candidateArguments,@decide_eq_false _ (decideDistinct args) again,Bool.false_eq_true,if_false]
      exact List.mem_filterMap.mpr ⟨(slot,index),pos,if_pos (decide_eq_true many)⟩)
  have same : ty = (env p q.decl {}).ty slot := by
    unfold ty
    rw [Admission.bodyScope_type]
    cases h : q.decl.slots[slot]? <;> simp [env,Env.ty,Env.slot,getElem!_def,h]
  rw [same] at plan
  split <;> rename_i h <;> simpa only [h,if_true,if_false,Required,Established] using plan

end Vive.Core.ScalarInputs
