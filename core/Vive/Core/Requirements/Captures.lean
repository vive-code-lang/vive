-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Operators

/-! The production worker pass submits every captured duty required by
    declarative typing, including shared readers and destination payloads. -/
namespace Vive.Core.Requirements
open Typing (Duty Permit)

private theorem slot (q : CheckedProc) (p : Checked) (plan) (i) :
    (Typing.env p q.decl plan).slot i = q.decl.slots[i]! := by
  simp only [Typing.env,Typing.Env.slot,List.getElem?_toArray,List.getElem!_eq_getElem?_getD]

private theorem input_is_some (src : Option ByteSource) (h : (src matches some (.input _))) : src.isSome := by
  cases src <;> first | contradiction | rfl

private theorem captured {q : CheckedProc} (need : Typing.captureDuty (Typing.env p q.decl plan) i formal = some d) :
    ∃ u, Parallel.capture loc (i < q.decl.args.length) q.decl.slots[i]! formal = some u ∧ u.goal = .property d.1.property d.2 := by
  unfold Typing.captureDuty at need
  simp only [slot] at need
  unfold Parallel.capture
  simp only [Id.run,pure,bind] at *
  split at need <;> try contradiction
  rename_i transported
  simp only [transported,Bool.false_eq_true,↓reduceIte]
  split at need
  · cases Option.some.inj need
    simp_all [Duty.property]
  rename_i noDest
  split at need <;> try contradiction
  rename_i allowed
  simp only [Typing.env,Bool.and_eq_true,Bool.or_eq_true] at allowed
  let s := q.decl.slots[i]!
  let omitted := (decide (i < q.decl.args.length) || (s.byteSource matches some (.input _))) && s.live && (s.ty.isMemoryView || s.ty.isTypedView)
  have required : omitted = false := Bool.eq_false_iff.mpr (by
    intro h
    simp only [omitted,Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨⟨has,live⟩,view⟩ := h
    exact allowed ⟨⟨live,has.imp_right (input_is_some _)⟩,view⟩)
  split
  · rename_i t eq
    exact (noDest t eq).elim
  change ∃ u : Use, (if omitted then none else some _) = some u ∧ u.goal = _
  simp only [required,Bool.false_eq_true,↓reduceIte]
  refine ⟨_,rfl,?_⟩
  dsimp only
  split at need <;> (try split at need) <;> cases Option.some.inj need
  all_goals first | rfl | (split <;> simp_all [Duty.property])

private theorem gate (seen : q.code[pc]? = some (.step .joinStart y n)) : Parallel.hasGate q ∧ pc ∈ Parallel.gates q := by
  obtain ⟨hi,hit⟩ := Array.getElem?_eq_some_iff.mp seen
  have yes : Parallel.hasGate q := Array.any_eq_true.mpr ⟨pc,hi,by simp only [hit]⟩
  refine ⟨yes,?_⟩
  simp only [Parallel.gates,yes,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact List.mem_filterMap.mpr ⟨(.step .joinStart y n,pc),List.mem_zipIdx_iff_getElem?.mpr (by simpa using seen),rfl⟩

theorem Inference.workers_present (r : Inference p instances seeds table) (enabled : hasWorkers p) : r.workers.isSome := by
  have check_ := r.restrictions
  unfold workerRestrictions needsWorkers at check_
  simp only [enabled,Bool.true_or,if_true] at check_
  cases h : p.callRestrictions instances .concurrent <;> rw [h] at check_
  · contradiction
  rw [←Except.ok.inj check_]; rfl

theorem Inference.workers_enabled (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (need : Parallel.hasGate q ∨ (q.decl.foreignMode == .transport)) : r.workers.isSome :=
  r.workers_present (List.any_eq_true.mpr ⟨q,proc,by rcases need with h | h <;> simp [h]⟩)

theorem Inference.parallel (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (need : Parallel.hasGate q ∨ (q.decl.foreignMode == .transport)) :
    ∃ uses, Parallel.requirements p q = .ok uses ∧
      ∀ u ∈ uses, ∀ k t, u.goal = .property k.property t → Valid p.records k t := by
  obtain ⟨w,yes⟩ := Option.isSome_iff_exists.mp (r.workers_enabled proc need)
  obtain ⟨b,_,sites,ok,read_⟩ := r.sites proc
  obtain ⟨uses,h,all,_⟩ := prepared_inputs ok read_
  change r.workers.elim (pure []) (fun _ => Parallel.requirements p q) = .ok uses at h
  rw [yes] at h
  refine ⟨uses,h,fun u hu k t goal => ?_⟩
  obtain ⟨fs,checked_,_⟩ := all u (List.mem_append_left _ (List.mem_append_right _ hu))
  exact checked_duty (a := (k,t)) checked_ (by simp [immediate,goal])

private theorem requirement_fold (p : Checked) (q : CheckedProc) : Parallel.requirements p q = (do
    let uses ← (Parallel.gates q).foldlM (Parallel.gateUses p q q.decl.args.length q.decl.slots.toArray) (Parallel.restrictions q)
    return Parallel.transported q ++ uses.reverse) := by
  unfold Parallel.requirements
  cases Parallel.gates q <;> rfl

theorem Inference.transport (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (travel : q.decl.foreignMode == .transport) (arg : s ∈ q.decl.args) (buffer : s.ty = .buf t) :
    Valid p.records .mobile t := by
  obtain ⟨uses,h,all⟩ := r.parallel proc (.inr travel)
  rw [requirement_fold] at h
  obtain ⟨_,_,e⟩ := Result.bind_ok h
  cases Except.ok.inj e
  let u : Use := ⟨.property .mobile t,q.decl.location,.direct "transported element",none⟩
  refine all u (List.mem_append_left _ ?_) _ _ rfl
  simp only [Parallel.transported,travel,if_true]
  exact List.mem_filterMap.mpr ⟨s,arg,by rw [buffer]⟩

/-- Pair each actual slot with its formal in order. The accumulator is a suffix. -/
theorem capture_sequence (q : CheckedProc) (loc) (acc) (actuals) (formals) :
    Parallel.addCaptures loc q.decl.args.length q.decl.slots.toArray acc actuals formals =
      ((actuals.zip formals).filterMap fun (i,f) => Parallel.capture loc (i < q.decl.args.length) q.decl.slots[i]! f).reverse ++ acc := by
  induction actuals generalizing acc formals with
  | nil => simp [Parallel.addCaptures]
  | cons i is ih =>
    cases formals with
    | nil => simp [Parallel.addCaptures]
    | cons f fs =>
      have e : q.decl.slots.toArray[i]! = q.decl.slots[i]! := by
        rw [Array.getElem!_eq_getD]
        simp
      simp only [Parallel.addCaptures,ih,e,List.zip_cons_cons,List.filterMap_cons]
      split <;> simp_all

theorem capture_bound (q : CheckedProc) (loc) (acc) (actuals) (formals) :
    (Parallel.addCaptures loc q.decl.args.length q.decl.slots.toArray acc actuals formals).length ≤
      min actuals.length formals.length + acc.length := by
  rw [capture_sequence,List.length_append,List.length_reverse,←List.length_zip]
  exact Nat.add_le_add_right (List.length_filterMap_le _ _) _

private abbrev duties (g : Typing.Env) (arm : Parallel.Arm) :=
  (arm.slots.zip (((g.callee arm.name).map Proc.args).getD [])).filterMap (fun (i,s) => Typing.captureDuty g i s)

private def Submits (uses : List Use) (needs : List Permit) :=
  ∀ d ∈ needs, ∃ u ∈ uses, u.goal = .property d.1.property d.2

private theorem Submits.more (h : Submits uses needs) (inc : uses ⊆ after) : Submits after needs := by
  intro d hd
  obtain ⟨u,hu,req⟩ := h d hd
  exact ⟨u,inc hu,req⟩

private theorem worker (q : CheckedProc) (read_ : Parallel.workerUses p loc q.decl.args.length q.decl.slots.toArray acc arm = .ok uses) :
    acc ⊆ uses ∧ Submits uses (duties (Typing.env p q.decl plan) arm) := by
  cases h : p.findProc? arm.name <;> simp only [Parallel.workerUses,h,capture_sequence] at read_
  · contradiction
  cases Except.ok.inj read_
  refine ⟨fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m),fun _ duty => ?_⟩
  simp only [duties,Typing.env,h,Option.map_some,Option.getD_some] at duty
  obtain ⟨⟨i,f⟩,m,need⟩ := List.mem_filterMap.mp duty
  obtain ⟨u,hit,req⟩ := captured (p := p) (plan := plan) (q := q) (loc := loc) need
  exact ⟨u,List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨(i,f),m,hit⟩)),req⟩

private abbrev collect (p : Checked) (q : CheckedProc) := Parallel.gateUses p q q.decl.args.length q.decl.slots.toArray

private theorem join (used : collect p q acc pc = .ok uses) :
    acc ⊆ uses ∧ Submits uses (Typing.captures (Typing.env p q.decl plan) q pc) := by
  cases s : Parallel.site q pc <;> simp only [collect,Parallel.gateUses,s,Except.mapError] at used
  · contradiction
  obtain ⟨_,_,ok⟩ := Result.bind_ok (by simpa only [Except.bind,bind] using used)
  obtain ⟨_,left_,right_⟩ := Result.bind_ok ok
  obtain ⟨ls,hs⟩ := worker (plan := plan) q left_
  obtain ⟨rs,ks⟩ := worker (plan := plan) q right_
  refine ⟨fun _ m => rs (ls m),fun d claim => ?_⟩
  simp only [Typing.captures,s,Id.run,pure,List.flatMap_cons,List.flatMap_nil,List.append_nil] at claim
  exact (List.mem_append.mp claim).elim ((hs.more rs) d) (ks d)

private theorem submitted {pcs : List Nat} (ran : pcs.foldlM (collect p q) acc = .ok out) :
    acc ⊆ out ∧ ∀ pc ∈ pcs, Submits out (Typing.captures (Typing.env p q.decl plan) q pc) := by
  induction pcs generalizing acc with
  | nil => cases Except.ok.inj ran; simp
  | cons pc pcs ih =>
    obtain ⟨_,one,more⟩ := Result.bind_ok ran
    obtain ⟨inc,here⟩ := join (plan := plan) one
    obtain ⟨later,there⟩ := ih more
    exact ⟨fun _ h => later (inc h),List.forall_mem_cons.mpr ⟨here.more later,there⟩⟩

/-- Capturing worker arguments retains each restriction supplied by a call site. -/
theorem restrictions_included (ok : Parallel.requirements p q = .ok uses) : Parallel.restrictions q ⊆ uses := by
  rw [requirement_fold] at ok
  obtain ⟨_,run,final⟩ := Result.bind_ok ok
  cases Except.ok.inj final
  exact fun _ mem => List.mem_append_right _ (List.mem_reverse.mpr ((submitted (plan := {}) run).1 mem))

theorem Inference.captures (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (read_ : q.code[pc]? = some (.step .joinStart y n)) (used : d ∈ Typing.captures (Typing.env p q.decl plan) q pc) :
    Valid p.records d.1 d.2 := by
  obtain ⟨trigger,here⟩ := gate read_
  obtain ⟨_,installed,all⟩ := r.parallel proc (.inl trigger)
  rw [requirement_fold] at installed
  obtain ⟨_,saw,out⟩ := Result.bind_ok installed
  cases Except.ok.inj out
  obtain ⟨u,mem,goal⟩ := (submitted saw).2 pc here d used
  exact all u (List.mem_append_right _ (List.mem_reverse.mpr mem)) _ _ goal

private theorem inspected_gates {pcs : List Nat} (ran : pcs.foldlM (collect p q) acc = .ok out) (mem : pc ∈ pcs) :
    ∃ a b, collect p q a pc = .ok b := by
  induction pcs generalizing acc with
  | nil => contradiction
  | cons n ns ih =>
    obtain ⟨_,one,more⟩ := Result.bind_ok ran
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,one⟩
    · exact ih more later

theorem Inference.gate_uses (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (read_ : q.code[pc]? = some (.step .joinStart y n)) :
    ∃ a b, Parallel.gateUses p q q.decl.args.length q.decl.slots.toArray a pc = .ok b := by
  obtain ⟨trigger,here⟩ := gate read_
  obtain ⟨_,installed,_⟩ := r.parallel proc (.inl trigger)
  rw [requirement_fold] at installed
  obtain ⟨_,saw,_⟩ := Result.bind_ok installed
  exact inspected_gates saw here

theorem Inference.gate_site (r : Inference p instances seeds table) (proc : q ∈ p.procs)
    (read_ : q.code[pc]? = some (.step .joinStart y n)) : ∃ site, Parallel.site q pc = .ok site := by
  obtain ⟨_,_,used⟩ := r.gate_uses proc read_
  cases e : Parallel.site q pc with
  | ok v => exact ⟨v,rfl⟩
  | error msg => simp only [Parallel.gateUses,e,Except.mapError] at used; contradiction

end Vive.Core.Requirements
