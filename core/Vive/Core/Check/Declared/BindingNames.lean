-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Representation
import Vive.Core.Check.NamedRoots

/-! Public slot positions persist through the private scope of an
    admitted body. Reified slot names satisfy the same constraints. -/
namespace Vive.Core
open Check Typing

private theorem local_known (ok : checkLocal p mode d = .ok ()) :
    checkWorkingNames d = .ok () := by
  unfold checkLocal at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  split at ok <;> try simp only [pure_bind] at ok
  case' h_1 => obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  all_goals
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,checked,_⟩ := Result.bind_ok ok
    exact atSource_ok checked

private theorem renamed (s : Slot) (alt : Option String) :
    (match alt with | some n => {s with name := n} | none => s).name = alt.getD s.name := by
  cases alt <;> rfl

theorem ValueInputs.workingNames_eq (d : Proc) :
    workingNames d = names (bodyScope d) := by
  unfold workingNames names bodyScope
  split
  · rename_i ordinary
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ordinary
    simp [ordinary.1,ordinary.2,formalName,workingName?,Proc.slots,Option.orElse,Id.run,pure]
  simp [Id.run,pure,Proc.slots,List.map_map,Function.comp_def]
  intro s _
  exact (renamed s _).symm

structure Check.ScopeNames (d : Proc) : Prop where
  staging : ValueInputs.validStaging d
  distinct : (names (ValueInputs.bodyScope d)).Nodup
  origins : ∀ s ∈ d.slots, ∀ n ∈ s.roots, (names (ValueInputs.bodyScope d)).idxOf n = (names d).idxOf n

theorem Check.scopeNames (ok : checkWorkingNames d = .ok ()) (public_ : (names d).Nodup) : ScopeNames d := by
  by_cases none : (d.valueInputs.isEmpty && d.stagedResults.isEmpty) = true
  · have same : ValueInputs.bodyScope d = d := by simp [ValueInputs.bodyScope,none,Id.run,pure]
    refine ⟨?_,?_,?_⟩
    · simp only [Bool.and_eq_true] at none
      simp [ValueInputs.validStaging,none.2]
    all_goals rw [same]
    · exact public_
    simp
  simp only [checkWorkingNames,none,↓reduceIte,pure_bind,ValueInputs.workingNames_eq] at ok
  by_cases valid : ValueInputs.validStaging d = true <;> simp only [valid,↓reduceIte] at ok <;> try contradiction
  obtain ⟨_,distinct,ok⟩ := Result.bind_ok ok
  refine ⟨valid,Identifier.distinct_iff.mp distinct,fun s mem n root => ?_⟩
  have m : n ∈ d.slots.flatMap Slot.roots := List.mem_flatMap.mpr ⟨s,mem,root⟩
  split at ok
  · rename_i empty
    simp [List.isEmpty_iff.mp empty] at m
  have checked := Result.forM_ok ok m
  split at checked
  · rename_i h
    simpa [names] using h
  contradiction

private def ExitScope (d : Proc) := ∀ n ∈ d.yes ++ d.no, n ∈ d.args.map (·.name)

private def Valid (d : Proc) :=
  checkWorkingNames d = .ok () ∧ (names d).Nodup ∧ ExitScope d

private theorem valid_frame (d : Proc) : Valid (Signature.frame d) = Valid d := by
  simp only [Valid,checkWorkingNames,Signature.frame,Signature.descriptor,Admission.contract,
    ValueInputs.workingNames,ValueInputs.validStaging,List.all_map,names,ExitScope,Proc.slots,List.map_map,List.flatMap_map,Function.comp_def,
    List.flatMap_append,List.map_append]
  rfl

private theorem extended (ok : checkIssued p e xs = .ok ()) (initial : Valid d)
    (head : Admission.contract e = Admission.contract d) (tail : e.locals = d.locals ++ xs) : Valid e := by
  unfold checkIssued at ok
  split at ok
  · rename_i empty
    simp only [List.isEmpty_iff.mp empty,List.append_nil] at tail
    let stored (x : Proc) := {Admission.contract x with locals := x.locals}
    have same : stored e = stored d := by simp [stored,head,tail]
    change Valid (stored e)
    rw [same]
    exact initial
  simp only [pure_bind] at ok
  obtain ⟨_,distinct,ok⟩ := Result.bind_ok ok
  obtain ⟨_,working,_⟩ := Result.bind_ok ok
  refine ⟨working,Identifier.distinct_iff.mp distinct,?_⟩
  change ExitScope (Admission.contract e)
  rw [head]
  exact initial.2.2

private theorem valid_at {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : d ∈ o.source.procs) (resolve : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b)
    (same : o.Frame q (o.candidate b)) : Valid q.decl := by
  obtain ⟨source,xs,head,tail,issued,ct,ls⟩ := Admission.resolveBody_issued resolve
  have shape := same.signature_frame.trans (Signature.frame_eq ct ls)
  rw [←valid_frame,shape,valid_frame]
  apply extended issued _ head tail
  have declared := declaration_local ok.declarations member
  exact ⟨local_known declared,declaration_slots_distinct ok.declarations member,
    (decl_header (local_decl declared).1).exits⟩

theorem Admission.Origin.Frame.scopeNames {o : Admission.Origin} (same : o.Frame q (o.candidate b))
    (ok : o.Produces input mode excluded p) (member : d ∈ o.source.procs)
    (resolve : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b) : ScopeNames q.decl :=
  Check.scopeNames (valid_at ok member resolve same).1 (valid_at ok member resolve same).2.1

private theorem valid {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (mem : q ∈ p.procs) : Valid q.decl := by
  obtain ⟨d,member,b,resolve,same⟩ := ok.frame mem
  exact valid_at ok member resolve same

theorem Admission.Origin.Produces.scopeNames {o : Admission.Origin}
    (ok : o.Produces input mode excluded p) (mem : q ∈ p.procs) : ScopeNames q.decl :=
  Check.scopeNames (valid ok mem).1 (valid ok mem).2.1

private def formal (d : Proc) := ValueInputs.formalName d.valueInputs d.stagedResults

private def exits (d : Proc) (ok : Bool) := if ok then d.yes else d.no

private def params (d : Proc) := d.args.map (·.name)

private theorem formals (d : Proc) (ok : Bool) :
    params (ValueInputs.bodyScope d) = (params d).map (formal d) ∧
    exits (ValueInputs.bodyScope d) ok = (exits d ok).map (formal d) := by
  unfold ValueInputs.bodyScope
  split
  · rename_i ordinary
    simp only [Bool.and_eq_true,List.isEmpty_iff] at ordinary
    have same : formal d = id := by funext n; simp [formal,ValueInputs.formalName,ordinary.1,ordinary.2]
    simp [same,Id.run,pure]
  cases ok <;> simp [Id.run,pure,formal,params,exits,List.map_map,Function.comp_def]

private theorem inject {f : α → β} {ls : List α}
    (distinct : (ls.map f).Nodup) (a_in : a ∈ ls) (b_in : b ∈ ls) (eq : f a = f b) : a = b := by
  induction ls with
  | nil => simp at a_in
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp a_in with ha | ha <;> rcases List.mem_cons.mp b_in with hb | hb
    · exact ha.trans hb.symm
    · exact (head (List.mem_map.mpr ⟨_,hb,eq.symm.trans (congrArg f ha)⟩)).elim
    · exact (head (List.mem_map.mpr ⟨_,ha,eq.trans (congrArg f hb)⟩)).elim
    · exact ih tail ha hb

private def mask (d : Proc) (ok : Bool) := d.args.map (d.liveOnExit ok)

private theorem mask_eq (d : Proc) : mask d ok = (params d).map ((exits d ok).contains ·) := by
  simp only [params,List.map_map]
  rfl

private theorem mask_visible (scope_ : ScopeNames d) (exit_ : ExitScope d) (ok : Bool) :
    mask (ValueInputs.bodyScope d) ok = mask d ok := by
  obtain ⟨args,output⟩ := formals d ok
  have nodup : ((params d).map (formal d)).Nodup := by
    rw [←args]
    have h := scope_.distinct
    simp only [names,Proc.slots,List.map_append] at h
    exact (List.pairwise_append.mp h).1
  rw [mask_eq,mask_eq,args,output,List.map_map]
  apply List.map_congr_left
  intro n mem
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨v,h,eq⟩
    have member : v ∈ params d := exit_ _ (by cases ok <;> simp_all [exits])
    rwa [inject nodup member mem eq] at h
  exact fun h => ⟨_,h,rfl⟩

theorem Admission.Origin.Produces.working_exit {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (mem : q ∈ p.procs) (b : Bool) :
    (ValueInputs.bodyScope q.decl).args.map ((ValueInputs.bodyScope q.decl).liveOnExit b) =
      q.decl.args.map (q.decl.liveOnExit b) :=
  mask_visible (ok.scopeNames mem) (valid ok mem).2.2 b

end Vive.Core
