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

def frameContract (d : Proc) := {contract d with locals := d.locals}

private theorem projected (eq : frameContract d = frameContract e) : contract d = contract e := by
  have x := congrArg contract eq
  exact x

private theorem storage (eq : frameContract d = frameContract e) : d.locals = e.locals := by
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

private theorem dispatch_frame (done : Check.dispatch scope d = .ok q) : frameContract q = frameContract d := by
  simp only [Check.dispatch,bind_pure,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at done
  apply preserves' _ _ _ frameContract done
  intro pc valid current next step
  obtain ⟨blocks,_,step⟩ := bind_ok step
  cases Except.ok.inj step
  simp only [Dispatch.install]
  split <;> rfl

private theorem finish_slots (d : Proc) (b : PlaceOperands.Builder) (seen : Std.HashSet String) (code : Array Line) :
    let out := PlaceOperands.finish d b seen code
    d.locals.length ≤ out.locals.length ∧ (seen.isEmpty → out.locals.length ≤ d.locals.length → out.locals = d.locals) := by
  simp only [PlaceOperands.finish,Id.run,pure,pure_bind]
  by_cases h : seen.isEmpty <;> simp [h]; omega

private theorem prepared_frame (done : Elaboration.prepare p scope methods d matches_ = .ok q) :
    contract q.decl = contract d ∧ d.locals.length ≤ q.decl.locals.length ∧
      (matches_.isEmpty → q.decl.locals.length ≤ d.locals.length → q.decl.locals = d.locals) := by
  unfold Elaboration.prepare at done
  split at done
  · simp only [pure_bind] at done
    obtain ⟨⟨b,starts⟩,_,done⟩ := bind_ok done
    split at done <;> try contradiction
    cases done
    exact ⟨rfl,finish_slots d b.toBuilder matches_ (b.initializers ++ b.lines)⟩
  cases done
  exact ⟨rfl,Nat.le_refl _,fun _ _ => rfl⟩

private theorem expanded_frame : frameContract (expandRefusals d) = frameContract d := by
  simp only [expandRefusals]
  split <;> rfl

private theorem placed_frame : frameContract (PlaceOperands.lower plan scope d code).1 = frameContract d := by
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

private def MatchFrame (d : Proc) (st : MProd Proc (MProd (Std.HashSet String) (Array Nat))) :=
  contract st.1 = contract d ∧ ((st.1.locals = d.locals ∧ st.2.1.isEmpty) ∨ d.locals.length < st.1.locals.length)

private theorem appended {d : Proc}
    (hit : Syntax.Variants.matchValue rs {d with locals := d.locals ++ [s], body := code} line n args = .ok q) :
    contract q = contract d ∧ d.locals.length < q.locals.length := by
  have h := matchValue_frame hit
  have eq := projected h
  have add := storage h
  exact ⟨eq,by simp [add]⟩

private theorem matched_frame (hit : matchCalls rs scope d = .ok (q,values)) :
    contract q = contract d ∧ ((q.locals = d.locals ∧ values.isEmpty) ∨ d.locals.length < q.locals.length) := by
  unfold matchCalls at hit
  split at hit
  · simp only [pure_bind, ← Array.forIn_toList] at hit
    obtain ⟨⟨out,results,starts⟩,run,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    change MatchFrame d ⟨out,results,starts⟩
    refine forIn_inv run (MatchFrame d) ⟨rfl,.inl ⟨rfl,rfl⟩⟩ ?_
    intro a _ s t inv step
    simp only at step
    split at step <;> try { cases Except.ok.inj step; exact inv }
    obtain ⟨q,calls,step⟩ := bind_ok step
    cases Except.ok.inj step
    obtain calls := problemAt_ok calls
    have previous : d.locals.length ≤ s.1.locals.length := by
      rcases inv.2 with ⟨eq,_⟩|less
      · exact Nat.le_of_eq (congrArg List.length eq.symm)
      exact Nat.le_of_lt less
    have more : contract q = contract s.1 ∧ s.1.locals.length < q.locals.length := by
      repeat' first
        | obtain ⟨_,_,calls⟩ := bind_ok calls
        | exact appended (d := s.1) calls
        | simp only at calls
        | split at calls
        | contradiction
    exact ⟨more.1.trans inv.1,.inr (Nat.lt_of_le_of_lt previous more.2)⟩
  · cases Except.ok.inj hit; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

private theorem uses_contract (same : contract a = contract b) :
    contract (uses rs a) = contract (uses rs b) := by
  have eq := congrArg (uses rs) same
  exact eq

theorem resolveBody_frame (hit : resolveBody p scope methods d = .ok b) :
    contract b.decl = declaredContract p.records d ∧
      (b.decl.locals = declaredLocals p.records d ∨ d.locals.length < b.decl.locals.length) := by
  unfold resolveBody at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    simp only [declaredContract,declaredLocals,if_pos leaf]
    repeat' split at hit
    all_goals cases Except.ok.inj hit; exact ⟨rfl,.inl rfl⟩
  simp only [if_neg leaf,pure_bind] at hit
  simp only [declaredContract,declaredLocals,if_neg leaf]
  obtain ⟨sent,dispatched,hit⟩ := bind_ok hit
  obtain ⟨⟨matched,results⟩,value,hit⟩ := bind_ok hit
  obtain ⟨prepared,ready,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  let expanded := expandRefusals prepared.decl
  let resolved := {expanded with
    args := expanded.args.map (Slot.resolveUses p.records)
    locals := expanded.locals.map (Slot.resolveUses p.records)}
  have sent_ := dispatch_frame dispatched
  obtain ⟨mat,locals⟩ := matched_frame value
  obtain ⟨prep,len,stored⟩ := prepared_frame ready
  have expand : frameContract expanded = frameContract prepared.decl := expanded_frame
  have init : contract expanded = contract d :=
    (projected expand).trans (prep.trans (mat.trans (projected sent_)))
  have place := placed_frame (d := resolved) (scope := scope) (plan := prepared.places) (code := code)
  cases Except.ok.inj hit
  refine ⟨(projected place).trans (uses_contract init),?_⟩
  have app : sent.locals = d.locals := storage sent_
  have raw : expanded.locals = prepared.decl.locals := storage expand
  have set : (PlaceOperands.lower prepared.places scope resolved code).1.locals = resolved.locals :=
    storage place
  change (PlaceOperands.lower prepared.places scope resolved code).1.locals = _ ∨
    d.locals.length < (PlaceOperands.lower prepared.places scope resolved code).1.locals.length
  rw [set]
  simp only [resolved,raw,List.length_map]
  by_cases growth : d.locals.length < prepared.decl.locals.length
  · exact Or.inr growth
  rcases locals with ⟨base,none_⟩|more
  · have same : matched.locals = d.locals := base.trans app
    rw [stored none_ (by rw [same]; omega),same]
    exact Or.inl rfl
  rw [app] at more
  exact Or.inr (Nat.lt_of_lt_of_le more len)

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
