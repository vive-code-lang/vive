-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.StoredWordPlan
import Vive.Core.StoredWord.Transfer.Proof
import Vive.Core.CallFrame.Outcomes
import Vive.Core.ReferenceHistory

/-! Word bounds established by a closed flow table hold on every visit. -/
namespace Vive.Core.StoredWord
open Reference

private theorem reaches {proc : CheckedProc}
    (fetch : proc.code[pc]? = some (.step op yes no)) (legal : ok = true ∨ CallFrame.canRefuse op) :
    (if ok then yes else no,transfer facts op ok) ∈ edges proc pc facts := by
  cases ok <;> simp_all [edges,outcomes]

theorem edge_sound (valid : Valid facts s) (step : Reference.RawStep proc policy pc s dst t) :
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

/-- Any machine whose steps respect the transfer keeps the table valid.
    The initial frame bounds admit arbitrary inputs. -/
theorem Certificate.valid_visit (c : Certificate proc flow)
    (trace : Analysis.Visit step start pc s)
    (sound : ∀ {pc facts s dst t}, Valid facts s → step pc s dst t →
      ∃ out, (dst,out) ∈ flow pc facts ∧ Valid out t) :
    ∃ facts, c.table[pc]?.join = some facts ∧ Valid facts s :=
  Analysis.closed_facts_on_visit c.closed (Valid.unknown start _)
    (fun h ok => beq_iff_eq.mp h ▸ join_valid ok) sound trace

private theorem register_bound (plan : Plan proc) (trace : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.bound? pc j = some cap) (value : readArg s (.reg j) = .ok w) : w.toNat ≤ cap := by
  cases plan with
  | none => contradiction
  | some c =>
    obtain ⟨facts,found,correct⟩ := c.valid_visit trace edge_sound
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

end Vive.Core.StoredWord
