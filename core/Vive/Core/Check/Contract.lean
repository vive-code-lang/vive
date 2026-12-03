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

private theorem dispatch_contract (done : Check.dispatch scope d = .ok q) : contract q = contract d := by
  simp only [Check.dispatch,bind_pure,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at done
  apply preserves' _ _ _ contract done
  intro pc valid current next step
  obtain ⟨blocks,_,step⟩ := bind_ok step
  cases Except.ok.inj step
  simp only [Dispatch.install]
  split <;> rfl

private theorem prepared_contract (done : Elaboration.prepare p scope methods d matches_ = .ok q) :
    contract q.decl = contract d := by
  unfold Elaboration.prepare at done
  repeat' first
    | contradiction
    | obtain ⟨_,_,done⟩ := bind_ok done
    | simp only at done
    | split at done
  all_goals cases Except.ok.inj done; rfl

private theorem expanded_contract : contract (expandRefusals d) = contract d := by
  simp only [expandRefusals]
  split <;> rfl

private theorem placed_contract : contract (PlaceOperands.lower plan scope d code).1 = contract d := by
  unfold PlaceOperands.lower
  split <;> rfl

private theorem live_contract : contract (LoanLiveness.elaborate callees quiet d code).1 = contract d := by
  unfold LoanLiveness.elaborate
  split <;> rfl

theorem Body.elaborate_contract (b : Body) : contract (b.elaborate callees quiet).decl = contract b.decl := by
  by_cases leaf : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp [elaborate,leaf]
  simp only [elaborate,if_neg leaf]
  exact live_contract

private theorem preserves {α σ : Type} (xs : List α) (z : σ) (step : α → σ → Result (ForInStep σ))
    (view : σ → β) {q : σ} (done : forIn xs z step = .ok q)
    (keep : ∀ a s t, step a s = .ok t → match t with | .yield b | .done b => view b = view s) :
    view q = view z :=
  preserves' xs z (fun a _ => step a) view done (fun a _ => keep a)

private theorem matchValue_contract (hit : Syntax.Variants.matchValue rs d line name words = .ok q) :
    contract q = contract d := by
  unfold Syntax.Variants.matchValue at hit
  repeat' first
    | contradiction
    | obtain ⟨_,fresh,hit⟩ := bind_ok hit
    | simp only at hit
    | split at hit
  cases Except.ok.inj hit
  apply preserves _ _ _ contract fresh
  intro _ _ _ step
  cases Except.ok.inj step
  rfl

private theorem problemAt_ok (done : problemAt loc v = .ok x) : v = .ok x := by
  cases v <;> first | contradiction | exact done

private theorem matched_contract (hit : matchCalls rs scope d = .ok (q,values)) : contract q = contract d := by
  unfold matchCalls at hit
  split at hit
  · simp only [pure_bind, ← Array.forIn_toList] at hit
    obtain ⟨⟨out,results,starts⟩,run,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    change contract out = contract d
    refine preserves _ _ _ (fun z : MProd Proc (MProd (Std.HashSet String) (Array Nat)) => contract z.1) run ?_
    intro a s t step
    simp only at step
    split at step <;> try { cases Except.ok.inj step; rfl }
    obtain ⟨q,calls,step⟩ := bind_ok step
    cases Except.ok.inj step
    obtain calls := problemAt_ok calls
    repeat' first
      | obtain ⟨_,_,calls⟩ := bind_ok calls
      | have match_ := matchValue_contract calls; exact match_
      | simp only at calls
      | split at calls
      | contradiction
  · cases Except.ok.inj hit; rfl

private theorem uses_contract (same : contract a = contract b) :
    contract (uses rs a) = contract (uses rs b) := by
  have eq := congrArg (uses rs) same
  exact eq

theorem resolveBody_contract (hit : resolveBody p scope methods d = .ok b) :
    contract b.decl = declaredContract p.records d := by
  unfold resolveBody at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    simp only [declaredContract,if_pos leaf]
    repeat' split at hit
    all_goals cases Except.ok.inj hit; rfl
  simp only [if_neg leaf,pure_bind] at hit
  simp only [declaredContract,if_neg leaf]
  obtain ⟨sent,dispatched,hit⟩ := bind_ok hit
  obtain ⟨⟨matched,results⟩,value,hit⟩ := bind_ok hit
  obtain ⟨prepared,ready,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  let expanded := expandRefusals prepared.decl
  let resolved := {expanded with
    args := expanded.args.map (Slot.resolveUses p.records)
    locals := expanded.locals.map (Slot.resolveUses p.records)}
  have init : contract expanded = contract d :=
    expanded_contract.trans ((prepared_contract ready).trans ((matched_contract value).trans (dispatch_contract dispatched)))
  have place := placed_contract (d := resolved) (scope := scope) (plan := prepared.places) (code := code)
  cases Except.ok.inj hit
  exact place.trans (uses_contract init)

theorem Origin.Produces.contract {o : Origin} (accepted : o.Produces p concrete excluded checked)
    (hit : q ∈ checked.procs) :
    ∃ d ∈ o.source.procs, Admission.contract q.decl = declaredContract p.records d := by
  obtain ⟨d,member,b,resolve,frame⟩ := accepted.frame hit
  have deco := congrArg Admission.contract frame.decl
  have same : Admission.contract q.decl = Admission.contract (o.candidate b).decl := deco
  rw [← accepted.records]
  exact ⟨d,member,same.trans (b.elaborate_contract.trans (resolveBody_contract resolve))⟩

end Vive.Core.Admission
