-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State
import Vive.Core.Reference.Refusal

/-! The scheduler can reject an allocation before the data machine
    enters the instruction. A successful allocation records a bank and
    an epoch. Moving or dropping a slot also updates its physical bank. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World)

theorem hit {q : CheckedProc} {pc : Nat} (h : q.code[pc]? = some op) : q.code[pc]! = op := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]

def plain : Op → Prop
  | .call .. => False
  | _ => True

private theorem machine (site : f.proc.code[f.pc]? = some (.step op yes no))
    (primitive : plain op) :
    Machine.advance graph policy f stack mem = (do
      let out ← runOp policy f.slots mem op
      return .next {f with pc := if out.ok then yes else no, slots := out.slots} stack out.mem) := by
  simp only [Machine.advance,site]
  split <;> rename_i eq <;> cases eq <;> first | rfl | contradiction

private def simple : Op → Bool
  | .alloc .. | .reserve .. | .fromWords .. | .move .. | .drop .. | .call .. => false
  | _ => true

private theorem simpleAlloc (h : simple op) : Scheduler.allocation? d (.step op y n) = none := by
  unfold Scheduler.allocation?
  split <;> first | rfl | (rename_i eq; cases eq <;> contradiction)

private theorem simplePlain (h : simple op) : plain op := by
  unfold plain; split <;> first | trivial | contradiction

private theorem simpleStep {a : Activation} (h : simple op)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    Scheduler.advanceFrame p cfg policy a w = (do
      let e ← runOp policy a.frame.slots w.memory op
      return (.active {a with frame := {a.frame with pc := if e.ok then y else n, slots := e.slots}},
        {w with memory := e.mem})) := by
  simp only [Scheduler.advanceFrame,hit ins,simpleAlloc h,machine ins (simplePlain h),bind_assoc,pure_bind]
  congr 1
  funext result
  split <;> first | (rename_i eq; cases eq <;> contradiction) | skip
  split <;> first | rfl | (rename_i eq; cases eq <;> contradiction)

private theorem rejected (scope : Scope) (isPlain : plain op) (can : op.canTakeFailure) : scope.refusal op := by
  unfold Scope.refusal
  split <;> first | rfl | assumption | contradiction

private theorem complex (scope : Scope) (isPlain : plain op) (h : ¬simple op) : scope.refusal op := by
  unfold Scope.refusal
  split <;> first | rfl | contradiction

private theorem Results.taken {α β γ : Type} {R : β → γ → Prop} {x : Result α}
    {left : α → Result β} {right : α → Result γ}
    (agree : ∀ v, x = .ok v → Results R (left v) (right v)) : Results R (x >>= left) (x >>= right) := by
  cases x with
  | error _ => rfl
  | ok v => exact agree v rfl

theorem primitive {w : World} (s : Activations p scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some (.step op i k))
    (right : b.frame.proc.code[b.frame.pc]? = some (.step op j l))
    (yes : Site p scope a.frame.proc b.frame.proc i j)
    (no : scope.refusal op → Site p scope a.frame.proc b.frame.proc k l) (isPlain : plain op) :
    Advance p scope Eq (Scheduler.advanceFrame p cfg policy a w) (Scheduler.advanceFrame q cfg policy b w) := by
  by_cases easy : simple op
  · rw [simpleStep easy left,simpleStep easy right]
    cases s with
    | at_ _ saved =>
      apply Results.taken
      intro e hit
      cases bit : e.ok
      · have fail := (runOp_outcome hit).resolve_left (by simp [bit])
        exact ⟨.active (.at_ (no (rejected scope isPlain fail)) saved),rfl⟩
      · exact ⟨.active (.at_ yes saved),rfl⟩
  have declined := no (complex scope isPlain easy)
  have one := machine (graph := p) (policy := policy) (stack := a.stack) (mem := w.memory) left isPlain
  have two := machine (graph := q) (policy := policy) (stack := b.stack) (mem := w.memory) right isPlain
  cases s with
  | @at_ a b _ _ _ _ _ _ _ _ site saved =>
    dsimp only at one two left right
    unfold simple at easy
    split at easy
    case' neg.at_.h_2 buf cap => by_cases owner : (b.decl.slots[buf]!.ty == Ty.owner) = true
    all_goals try contradiction
    all_goals
      simp only [Scheduler.advanceFrame,hit left,hit right,Scheduler.allocation?,one,two,bind_assoc,pure_bind,
        site.header.type]
      try simp only [owner,Bool.false_eq_true,↓reduceIte]
      repeat' first
        | exact ⟨.active (.at_ declined saved),rfl⟩
        | exact ⟨.active (.at_ yes saved),rfl⟩
        | apply Results.shared; intro e
        | simp only [pure_bind]
        | split

end Vive.Compiler.Correspondence.Scheduling
