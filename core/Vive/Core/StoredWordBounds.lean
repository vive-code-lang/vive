-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordPlan
import Vive.Core.StoredWord.Transfer.Proof
import Vive.Core.Optimize.Elision.Provider

/-! Word bounds established by a closed flow table hold on every visit. -/
namespace Vive.Core.StoredWord
open Reference

private theorem reaches {proc : CheckedProc}
    (fetch : proc.code[pc]? = some (.step op yes no)) (legal : ok = true ∨ CallFrame.canRefuse op) :
    (if ok then yes else no,transfer facts op ok) ∈ edges proc pc facts := by
  cases ok <;> simp_all [edges,outcomes]

private theorem edge_sound (valid : Valid facts s) (step : Reference.RawStep proc policy pc s dst t) :
    ∃ out, (dst,out) ∈ edges proc pc facts ∧ Valid out t := by
  cases step with
  | jump atPC => exact ⟨facts,by simp [edges,outcomes,atPC],valid⟩
  | @op m instr out yes no atPC raw =>
    exact ⟨_,reaches atPC (CallFrame.ordinary raw),valid.primitive raw⟩
  | @scheduled instr yes no ok _ atPC event =>
    refine ⟨_,reaches atPC (CallFrame.scheduled event),
      valid.step ?_ ?_⟩
    · cases event <;> intro _ _ hit <;> contradiction
    · cases event <;> intro _ hit <;> contradiction
  | @denied instr yes _ atPC why =>
    refine ⟨_,reaches (ok := false) atPC (.inr (CallFrame.denied why)),
      valid.step ?_ (fun _ _ _ => rfl)⟩
    cases why <;> intro _ _ hit <;> contradiction
  | @windowRefused _ name types args w ws yes atPC =>
    exact ⟨_,reaches (ok := false) atPC (.inr rfl),
      valid.kept (written := args) (fun _ _ => rfl)⟩
  | @call yes no args name types windows atPC ok returned =>
    exact ⟨_,reaches (ok := ok) atPC (.inr rfl),
      valid.kept (Range.call_other _ returned args)⟩

private theorem join_valid (right : Valid r s) : Valid (Frame.join l r) s := by
  intro i w found
  by_cases all : w = 0
  · subst w; exact word_le_max _
  obtain ⟨a,b,_,hr,rfl⟩ := Frame.get_join l r i w found all
  cases a <;> cases b <;> simp [Frame.joinValue,decode] at *
  all_goals first | exact word_le_max _ | exact Nat.le_trans (right _ _ hr) (Nat.le_max_right ..)

private theorem register_bound (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.bound? pc j = some cap) (value : readArg s (.reg j) = .ok w) : w.toNat ≤ cap := by
  cases plan with
  | none => contradiction
  | some c =>
    have initialOK : Valid (entry proc) start := Valid.unknown start _
    obtain ⟨facts,found,correct⟩ := Analysis.closed_facts_on_visit c.closed initialOK
      (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) edge_sound trace
    change (c.table[pc]?).join = some facts at found
    change ((c.table[pc]?).join.bind fun fs => (fs.get? j).map decode) = some cap at hit
    rw [found] at hit
    cases atSlot : facts.get? j with
    | none => simp [atSlot] at hit
    | some code =>
      simp [atSlot] at hit
      simpa [← hit,Range.seen value] using correct j code atSlot

/-- A reachable word has the compiler's upper bound after any loop backedge,
    refused window or ordinary call return. -/
theorem Plan.upper_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  cases a with
  | lit k =>
    change Except.ok k = Except.ok w at value
    cases value
    exact Nat.le_of_eq (Option.some.inj hit)
  | reg j => exact register_bound plan trace hit value

theorem Plan.upper_bound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.upper? pc a = some cap) (value : readArg s a = .ok w) : w.toNat ≤ cap := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.upper_on_visit trace.toRaw hit value

private theorem minimum_le {s : Slots} (read : readArg s a = .ok w) : minimum a ≤ w := by
  cases a with
  | reg => exact UInt64.zero_le
  | lit n =>
    change Except.ok n = Except.ok w at read
    cases read
    exact UInt64.le_refl _

theorem Plan.comparison_on_visit (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  cases hx : plan.upper? pc x with
  | none => simp [Plan.comparison?,hx] at decided
  | some m =>
    cases hy : plan.upper? pc y with
    | none => simp [Plan.comparison?,hx,hy] at decided
    | some n =>
      apply cmp.onIntervals_sound (minimum_le left) (le_ceiling (plan.upper_on_visit trace hx left))
        (minimum_le right) (le_ceiling (plan.upper_on_visit trace hy right))
      simpa [Plan.comparison?,hx,hy] using decided

theorem Plan.comparison_sound (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (decided : plan.comparison? pc cmp x y = some take)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : cmp.eval a b = take := by
  obtain ⟨_,trace⟩ := reach.history
  exact plan.comparison_on_visit trace.toRaw decided left right

theorem Plan.value_fits (plan : Plan proc) (reach : Reachable prog policy root args initial proc pc s)
    (hit : plan.admits pc arg layout = true) (value : readArg s arg = .ok w) : w ≤ layout.maxValue := by
  cases arg with
  | lit => contradiction
  | reg j =>
    cases found : plan.bound? pc j with
    | none => simp [Plan.admits,found] at hit
    | some cap =>
      simp [Plan.admits,found] at hit
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (plan.upper_bound (a := .reg j) reach found value) hit)

private def Advanced (inputs : InputPlan) (proc : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ facts, Valid facts s → ∃ out, (dst,out) ∈ heldEdges inputs.writes proc pc facts ∧ Valid out t

private theorem advanced_call (site : proc.code[pc]? = some (.step (.call name types args ws) yes no))
    (ok : Bool) (same : ∀ i, i ∉ inputs.writes name args → t[i]? = s[i]?) :
    Advanced inputs proc pc s (if ok then yes else no) t := by
  intro facts valid
  refine ⟨forget facts (inputs.writes name args),?_,?_⟩
  · cases ok <;> simp [heldEdges,site]
  · exact valid.kept same

private theorem heldVisit (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots) :
    Analysis.Visit (Advanced inputs proc) start pc slots := by
  induction trace with
  | entry => exact .entry
  | jump _ site ih =>
    refine .next ih fun facts ok => ?_
    simpa [heldEdges,site] using edge_sound ok (.jump (policy := policy) site)
  | op _ site ran ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      contradiction
    · exact edge_sound ok (.op site ran)
  | denied _ site why ih =>
    refine .next ih fun facts ok => ?_
    have eligible := Provider.mayDeny why
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases eligible
    · exact edge_sound ok (.denied (policy := policy) site eligible)
  | scheduled _ site obs ih =>
    refine .next ih fun facts ok => ?_
    unfold heldEdges
    split
    · rename_i eq
      rw [site] at eq
      cases Option.some.inj eq
      cases obs
    · exact edge_sound ok (.scheduled (policy := policy) site obs)
  | windowRefused _ site _ ih => exact .next ih (advanced_call site false fun _ _ => rfl)
  | call _ site prep found child _ ih _ =>
    exact .next ih (advanced_call site _ fun _ kept => held.call prep found child kept)
  | native _ site prep found _ reply ih =>
    exact .next ih (advanced_call site _ fun _ kept => held.native prep found reply kept)

theorem retained_bound (held : InputPlan.Held graph inputs grant)
    (trace : Provider.History graph policy grant proc start pc slots)
    (row : (retainedBounds inputs.writes proc).bind (fun table => table[pc]?.join) = some facts)
    (read : readArg slots arg = .ok w) : w.toNat ≤ Frame.upper facts arg := by
  obtain ⟨table,solved,atPC⟩ := Option.bind_eq_some.mp row
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some.mp solved
  have initialOK : Valid (entry proc) start := Valid.unknown start _
  obtain ⟨_,eq,valid⟩ := Analysis.closed_facts_on_visit c.closed initialOK
    (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) (fun ok next => next _ ok) (heldVisit held trace)
  have := Option.some.inj (eq.symm.trans atPC)
  subst facts
  exact valid.arg read

end Vive.Core.StoredWord
