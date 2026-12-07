-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Origin

/-! A callable declaration retains its contract across body resolution
    and local lowering. The typed arguments of a resolved body carry
    structural permission information obtained from the input records. -/

namespace Vive.Core.Admission

open Check Result

/-- Remove implementation fields that elaboration can change. -/
def contract (d : Proc) := {d with body := #[],labels := [],locals := [],deadlockFree := false,callback := none}

def uses (rs : List Record) (d : Proc) := {d with args := d.args.map (Slot.resolveUses rs)}

def declaredContract (rs : List Record) (d : Proc) :=
  contract (if d.nativeLeaf.isSome || d.isMethod then d else uses rs d)

def frameContract (d : Proc) := {contract d with locals := d.locals,callback := d.callback}

theorem projected (eq : frameContract d = frameContract e) : contract d = contract e := by
  have x := congrArg contract eq
  exact x

theorem callback_eq (eq : frameContract d = frameContract e) : d.callback = e.callback := by
  have copied := congrArg Proc.callback eq
  exact copied

theorem storage (eq : frameContract d = frameContract e) : d.locals = e.locals := by
  have x := congrArg Proc.locals eq
  exact x

def declaredLocals (rs : List Record) (d : Proc) :=
  if d.nativeLeaf.isSome || d.isMethod then d.locals else d.locals.map (Slot.resolveUses rs)

private theorem preserves' {α σ : Type} (xs : List α) (z : σ)
    (step : (a : α) → a ∈ xs → σ → Result (ForInStep σ)) (view : σ → β) {q : σ}
    (done : forIn' xs z step = .ok q)
    (keep : ∀ a h s t, step a h s = .ok t → match t with | .yield b | .done b => view b = view s) :
    view q = view z := by
  induction xs generalizing z with
  | nil => cases Except.ok.inj done; rfl
  | cons a xs ih =>
    rw [List.forIn'_cons] at done
    obtain ⟨next,one,done⟩ := bind_ok done
    have moved := keep _ _ _ _ one
    cases next with
    | done y => cases Except.ok.inj done; exact moved
    | yield y => exact (ih y _ done (fun x h => keep x (List.mem_cons_of_mem _ h))).trans moved

theorem dispatch_frame (done : Check.dispatch scope d = .ok q) : frameContract q = frameContract d := by
  simp only [Check.dispatch,bind_pure,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at done
  apply preserves' _ _ _ frameContract done
  intro pc valid current next step
  obtain ⟨blocks,_,step⟩ := bind_ok step
  cases Except.ok.inj step
  simp only [Dispatch.install]
  split <;> rfl

private theorem prepared_header (done : Elaboration.prepare p scope methods d matches_ = .ok q) :
    q.decl.callback = d.callback ∧ ∃ added, contract q.decl = contract d ∧ q.decl.locals = matches_.originals d ++ added ∧
      checkIssued p q.decl added = .ok () := by
  unfold Elaboration.prepare at done
  split at done
  · simp only [pure_bind] at done
    obtain ⟨⟨b,starts⟩,_,done⟩ := bind_ok done
    obtain ⟨_,tested,done⟩ := bind_ok done
    cases done
    let out := b.finish d (matches_.originals d) starts
    have checked : b.validate p d out = .ok () := of_mapError tested
    unfold Elaboration.Builder.validate at checked
    split at checked <;> try contradiction
    exact ⟨rfl,out.added,rfl,rfl,checked⟩
  rename_i plain
  have empty : matches_.originals? = none := by
    cases h : matches_.originals? with
    | none => rfl
    | some xs => simp [Elaboration.needsPreparation,h] at plain
  simp only [MatchResults.originals,empty,Option.getD_none]
  cases done
  exact ⟨rfl,[],rfl,(List.append_nil _).symm,rfl⟩

theorem prepared_frame (done : Elaboration.prepare p scope methods d matches_ = .ok q) :
    ∃ added, contract q.decl = contract d ∧ q.decl.locals = matches_.originals d ++ added ∧
      checkIssued p q.decl added = .ok () := (prepared_header done).2

theorem expanded_frame : frameContract (expandRefusals d) = frameContract d := by
  simp only [expandRefusals]
  split <;> rfl

theorem placed_frame : frameContract (PlaceOperands.lower plan scope d code).1 = frameContract d := by
  unfold PlaceOperands.lower
  split <;> rfl

private theorem live_frame : frameContract (LoanLiveness.elaborate callees quiet d code).1 = frameContract d := by
  unfold LoanLiveness.elaborate
  split <;> rfl

theorem Body.elaborate_frame (b : Body) : frameContract (b.elaborate callees quiet).decl = frameContract b.decl := by
  by_cases leaf : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp [elaborate,leaf]
  simp only [elaborate,if_neg leaf]
  exact live_frame

theorem Body.elaborate_contract (b : Body) : contract (b.elaborate callees quiet).decl = contract b.decl :=
  projected b.elaborate_frame

private theorem preserves {α σ : Type} (xs : List α) (z : σ) (step : α → σ → Result (ForInStep σ))
    (view : σ → β) {q : σ} (done : forIn xs z step = .ok q)
    (keep : ∀ a s t, step a s = .ok t → match t with | .yield b | .done b => view b = view s) :
    view q = view z :=
  preserves' xs z (fun a _ => step a) view done (fun a _ => keep a)

private theorem matchValue_frame (hit : Syntax.Variants.matchValue rs d line name words = .ok q) :
    frameContract q = frameContract d := by
  unfold Syntax.Variants.matchValue at hit
  repeat' first
    | contradiction
    | obtain ⟨_,fresh,hit⟩ := bind_ok hit
    | simp only at hit
    | split at hit
  cases Except.ok.inj hit
  apply preserves _ _ _ frameContract fresh
  intro _ _ _ step
  cases Except.ok.inj step
  rfl

private theorem problemAt_ok (done : problemAt loc v = .ok x) : v = .ok x := by
  cases v <;> first | contradiction | exact done

structure MatchFrame (d q : Proc) : Prop where
  callback : q.callback = d.callback
  header : contract q = contract d
  locals : ∃ added, q.locals = d.locals ++ added ∧ ∀ t ∈ added, t.placeHome = none

private theorem appended {d : Proc}
    (hit : Syntax.Variants.matchValue rs {d with locals := d.locals ++ [t], body := code} line n args = .ok q)
    (old : MatchFrame base d) (fresh : t.placeHome = none) : MatchFrame base q := by
  have h := matchValue_frame hit
  have head := projected h
  have add := storage h
  change q.locals = d.locals ++ [t] at add
  obtain ⟨xs,prev,plain⟩ := old.locals
  exact ⟨(callback_eq h).trans old.callback,head.trans old.header,xs ++ [t],by rw [add,prev,List.append_assoc],List.forall_mem_append.mpr ⟨plain,by simp [fresh]⟩⟩

private theorem MatchFrame.refl (d : Proc) : MatchFrame d d := ⟨rfl,rfl,[],by simp⟩

private theorem MatchFrame.relabel (h : MatchFrame d q) (ls : List (String × Nat)) (b : Array Line) :
    MatchFrame d {q with labels := ls,body := b} :=
  ⟨h.callback,h.header,h.locals⟩

theorem matched_frame (hit : matchCalls rs scope d = .ok (q,values)) :
    MatchFrame d q ∧ values.originals q = d.locals := by
  unfold matchCalls at hit
  split at hit
  · simp only [pure_bind, ← Array.forIn_toList] at hit
    obtain ⟨⟨out,results,starts⟩,run,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    have all : MatchFrame d out := by
      refine forIn_inv run (fun z => MatchFrame d z.1) ((MatchFrame.refl d).relabel _ _) ?_
      intro a _ s t prev step
      simp only at step
      split at step <;> try { cases Except.ok.inj step; exact prev.relabel _ _ }
      obtain ⟨v,calls,step⟩ := bind_ok step
      cases Except.ok.inj step
      obtain calls := problemAt_ok calls
      repeat' first
        | obtain ⟨_,_,calls⟩ := bind_ok calls
        | exact appended (d := s.1) calls prev rfl
        | simp only at calls
        | split at calls
        | contradiction
    exact ⟨all.relabel _ _,rfl⟩
  · cases Except.ok.inj hit; exact ⟨MatchFrame.refl _,rfl⟩

private theorem uses_contract (same : contract a = contract b) :
    contract (uses rs a) = contract (uses rs b) := by
  have eq := congrArg (uses rs) same
  exact eq

theorem resolveBody_issued (hit : resolveBody p scope methods d = .ok b) :
    ∃ source added, contract source = contract d ∧ source.locals = d.locals ++ added ∧
      checkIssued p source added = .ok () ∧
      contract b.decl = declaredContract p.records source ∧ b.decl.locals = declaredLocals p.records source := by
  unfold resolveBody at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    repeat' split at hit
    all_goals
      cases Except.ok.inj hit
      refine ⟨d,[],rfl,(List.append_nil _).symm,rfl,?_⟩
      simp [declaredContract,declaredLocals,leaf,contract]
  simp only [if_neg leaf,pure_bind] at hit
  obtain ⟨sent,dispatched,hit⟩ := bind_ok hit
  obtain ⟨⟨matched,results⟩,value,hit⟩ := bind_ok hit
  obtain ⟨prepared,ready,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  let expanded := expandRefusals (scope.apply prepared).decl
  let resolved := {expanded with
    args := expanded.args.map (Slot.resolveUses p.records)
    locals := expanded.locals.map (Slot.resolveUses p.records)}
  have sent_ := dispatch_frame dispatched
  obtain ⟨mat,originals⟩ := matched_frame value
  obtain ⟨added,prep,locals,issued⟩ := prepared_frame ready
  have same := prep.trans (mat.header.trans (projected sent_))
  have ordinary : ¬(prepared.decl.nativeLeaf.isSome || prepared.decl.isMethod) = true := by
    have status := congrArg (fun x : Proc => x.nativeLeaf.isSome || x.isMethod) same
    change (prepared.decl.nativeLeaf.isSome || prepared.decl.isMethod) = _ at status
    rw [status]; exact leaf
  have expand : frameContract expanded = frameContract prepared.decl := expanded_frame (d := (scope.apply prepared).decl)
  have place := placed_frame (d := resolved) (scope := scope) (plan := prepared.places) (code := code)
  cases Except.ok.inj hit
  refine ⟨prepared.decl,added,same,?_,issued,?_⟩
  · change prepared.decl.locals = results.originals matched ++ added at locals
    rw [originals,storage sent_] at locals
    exact locals
  simp only [declaredContract,declaredLocals,if_neg ordinary]
  exact ⟨(projected place).trans (uses_contract (projected expand)),
    (storage place).trans (congrArg (List.map (Slot.resolveUses p.records)) (storage expand))⟩

/-- A native or method callback may be redirected to a fixed implementation. -/
theorem resolveBody_callback (run : resolveBody p scope methods d = .ok b) :
    b.decl.callback = d.callback ∨ ∃ n ts target, d.callback = some (n,ts) ∧
      methods.target? n ts = some target ∧ b.decl.callback = some (target,[]) := by
  unfold resolveBody at run
  split at run
  · split at run <;> try {cases run; exact .inl rfl}
    split at run <;> try {cases run; exact .inl rfl}
    cases run
    exact .inr ⟨_,_,_,by assumption,by assumption,rfl⟩
  simp only [pure_bind] at run
  obtain ⟨_,dispatch,run⟩ := bind_ok run
  obtain ⟨⟨_,_⟩,mat,run⟩ := bind_ok run
  obtain ⟨prepared,ready,run⟩ := bind_ok run
  obtain ⟨code,_,run⟩ := bind_ok run
  cases run
  exact .inl ((callback_eq (placed_frame (d := (resolution p scope (scope.apply prepared)).decl)
    (scope := scope) (plan := prepared.places) (code := code))).trans
    ((callback_eq (expanded_frame (d := (scope.apply prepared).decl))).trans
      ((prepared_header ready).1.trans ((matched_frame mat).1.callback.trans (callback_eq (dispatch_frame dispatch))))))

private theorem declared_same (same : contract a = contract b) : declaredContract rs a = declaredContract rs b := by
  have leaf := congrArg (fun d : Proc => d.nativeLeaf.isSome || d.isMethod) same
  change (a.nativeLeaf.isSome || a.isMethod) = (b.nativeLeaf.isSome || b.isMethod) at leaf
  unfold declaredContract
  rw [leaf]
  split
  · exact same
  · exact uses_contract same

theorem resolveBody_frame (hit : resolveBody p scope methods d = .ok b) :
    contract b.decl = declaredContract p.records d ∧
      (b.decl.locals = declaredLocals p.records d ∨ d.locals.length < b.decl.locals.length) := by
  obtain ⟨src,added,same,tail,_,head,locals⟩ := resolveBody_issued hit
  refine ⟨head.trans (declared_same same),?_⟩
  have leaf := congrArg (fun d : Proc => d.nativeLeaf.isSome || d.isMethod) same
  change (src.nativeLeaf.isSome || src.isMethod) = (d.nativeLeaf.isSome || d.isMethod) at leaf
  rw [locals]
  simp only [declaredLocals,leaf,tail]
  cases added <;> split <;> simp

theorem resolveBody_contract (hit : resolveBody p scope methods d = .ok b) :
    contract b.decl = declaredContract p.records d :=
  (resolveBody_frame hit).1

theorem Origin.Produces.contract {o : Origin} (accepted : o.Produces p concrete excluded checked)
    (hit : q ∈ checked.procs) :
    ∃ d ∈ o.source.procs, Admission.contract q.decl = declaredContract p.records d := by
  obtain ⟨d,member,b,resolve,frame⟩ := accepted.frame hit
  have deco := congrArg Admission.contract frame.decl
  have same : Admission.contract q.decl = Admission.contract (o.candidate b).decl := deco
  rw [← accepted.records]
  exact ⟨d,member,same.trans (b.elaborate_contract.trans (resolveBody_contract resolve))⟩

end Vive.Core.Admission
