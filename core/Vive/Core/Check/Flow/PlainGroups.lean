-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Effects
import Vive.Core.Check.Flow.Plain
import Vive.Core.Check.Flow.RecordLookup

/-! Frame writes for product and sum operations without declared
    parents. An in-place product can retain a resource partition. -/
namespace Vive.Core.Check.Flow.Plain

open Result
open Typing (fillGroup group_comm takeState)
open Typing.Plain

private theorem clears_first (s : Live) (ids : List Nat) (i : Nat) :
    mark (fillGroup (mark s i false) ids (fun _ => .vacant)) i true =
      (fillGroup s ids (fun _ => .vacant)).setIfInBounds i .live := by
  change (fillGroup (s.setIfInBounds i .vacant) ids _).setIfInBounds i .live = _
  rw [group_comm (w := fun _ => .vacant) (.inr rfl),Array.setIfInBounds_setIfInBounds]

theorem loop_success {step : α → β → Result (ForInStep β)} {apply_ : β → α → β} {xs : List α}
    (each : ∀ i ∈ xs, ∀ row, Ensures (· = .yield (apply_ row i)) (step i row)) (base : β) :
    Ensures (· = xs.foldl apply_ base) (forIn xs base step) := by
  induction xs generalizing base with
  | nil => exact Edits.out rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Edits.through (each _ List.mem_cons_self base)
    intro act eq; cases eq
    exact ih (fun i hi => each i (List.mem_cons_of_mem _ hi)) _

private theorem collect {purpose : α → β → Result (ForInStep β)} {apply_ : β → α → β} {xs : List α}
    (ran : forIn xs base purpose = .ok row)
    (each : ∀ i ∈ xs, ∀ row, Ensures (· = .yield (apply_ row i)) (purpose i row)) :
    row = xs.foldl apply_ base := by
  have h := loop_success each base
  unfold Ensures at h
  exact h _ ran

local macro "outputs" : tactic => `(tactic|
  (dsimp only [run,Typing.restoresOctets,creates,Typing.loanSource];
   simp [Id.run,pure,bind,Typing.apply_tail,Typing.group_apply]))

theorem Unbound.ending :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.endLoans ids),s)) (Check.transfer c pc held s (.endLoans ids)) := by
  dsimp only [Check.transfer]
  simp only [bind_assoc,pure_bind,ensures_bind,ensures_pure,fill_mark]
  intros
  outputs

theorem Unbound.inject (h : Unbound c) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.inject d n ids),s)) (Check.transfer c pc held s (.inject d n ids)) := by
  simp only [Check.transfer,Check.moveFields,Slot.exactRoot?,h,Option.bind,bind_assoc,pure_bind,ensures_bind,ensures_pure,fill_mark]
  intros
  outputs
  exact clears_first _ _ _

theorem Unbound.pack (h : Unbound c) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.pack d ids),s)) (Check.transfer c pc held s (.pack d ids)) := by
  by_cases ip : partition c.slot d ids <;>
    simp only [Check.transfer,Check.moveFields,h,ip,↓reduceIte,bind_assoc,pure_bind,ensures_bind,ensures_pure,fill_mark] <;>
    intros <;> rename_i row ran
  all_goals repeat' first | obtain ⟨_,_,ran⟩ := bind_ok ran | split at ran | contradiction
  all_goals cases Except.ok.inj ran; outputs; exact clears_first _ _ _

theorem Unbound.inspect (h : Unbound c) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.caseOf a n ids true),s)) (Check.transfer c pc held s (.caseOf a n ids true)) := by
  simp only [Check.transfer,h.borrow,List.foldlM_pure,bind_assoc,pure_bind,ensures_bind,ensures_pure]
  intros
  outputs
  rfl

theorem Unbound.consume (h : Unbound c) (apart : a ∉ ids) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.caseOf a n ids false),s)) (Check.transfer c pc held s (.caseOf a n ids false)) := by
  simp only [Check.transfer,Slot.exactRoot?,h,Option.bind,bind_assoc,pure_bind,ensures_bind,ensures_pure]
  intros
  rename_i row ran
  have eq : row = ids.foldl (fun x i => mark x i true) (mark s a false) := by
    refine collect ran ?_
    intro i _ base
    split <;> first | exact Edits.failed | exact Edits.out rfl
  rw [eq,fill_mark]
  outputs
  exact group_comm (.inl apart)

theorem Unbound.unpack (h : Unbound c) (link : Products c g) (apart : a ∉ ids) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s (.unpack a ids) (takeState g s (.unpack a ids)),s))
      (Check.transfer c pc held s (.unpack a ids)) := by
  have eq := link.payload (s := s) a ids
  unfold Ensures at eq
  cases ip : partition c.slot a ids <;> rw [ip] at eq
  all_goals simp only [Check.transfer,openPositions,h,ip,↓reduceIte,Bool.false_eq_true,bind_assoc,pure_bind,ensures_bind,ensures_pure]
  all_goals intros; rename_i row ran; rw [eq row ran]; outputs; exact group_comm (.inl apart)

theorem Unbound.produces (h : Unbound c) (link : Products c g) (apart : Apart op) (local_ : localOp op) :
    Ensures (· = (run c.decl (fun i => (c.slot i).ty) s op (takeState g s op),s)) (Check.transfer c pc held s op) := by
  by_cases fixed : Edits.repeated op = false
  · rw [Typing.takeState_vacant (fun a ids eq => by subst op; contradiction)]
    exact simple h fixed apart
  case neg =>
    cases op
    case' bank b => cases b
    all_goals try contradiction
    case endLoans => exact Unbound.ending
    case inject => exact h.inject
    case caseOf a n ids loan =>
      cases loan
      · exact h.consume apart
      · exact h.inspect
    case pack => exact h.pack
    case unpack => exact h.unpack link apart

end Vive.Core.Check.Flow.Plain
