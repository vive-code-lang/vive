-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Interleaving.Launch
import Vive.Core.Reference.Refusal

/-! The scheduler can reject an allocation before the data machine
    enters the instruction. A successful allocation records a bank and
    an epoch. Moving or dropping a slot also updates its physical bank. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World)

theorem hit {q : CheckedProc} {pc : Nat} (h : q.code[pc]? = some op) : q.code[pc]! = op :=
  Interleaving.hit h

def plain : Op → Prop
  | .call .. => False
  | _ => True

private def simple : Op → Bool
  | .alloc .. | .reserve .. | .fromWords .. | .move .. | .drop .. | .call .. => false
  | _ => true

private theorem simpleStep {a : Activation} (h : simple op) (noCall : ∀ name ts args ws, op ≠ .call name ts args ws)
    (ins : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    Scheduler.advanceFrame p cfg policy a w = (do
      let e ← runOp policy a.frame.slots w.memory op
      return (.active {a with frame := {a.frame with pc := if e.ok then y else n, slots := e.slots}},
        {w with memory := e.mem})) := by
  have free : Scheduler.allocation? a.frame.proc.decl (.step op y n) = none := by
    cases op <;> first | contradiction | rfl
  rw [Scheduler.advanceFrame,hit ins,free,Machine.advance_primitive ins noCall]
  dsimp only
  rw [pure_bind,bind_assoc]
  congr 1
  funext result
  cases op <;> first | contradiction | rfl

private theorem rejected (scope : Scope) (isPlain : plain op) (can : op.canTakeFailure) : scope.refusal op := by
  cases op <;> first | contradiction | assumption | rfl

private theorem complex (scope : Scope) (isPlain : plain op) (h : ¬simple op) : scope.refusal op := by
  cases op <;> first | contradiction | rfl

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
  have noCall : ∀ name ts args ws, op ≠ .call name ts args ws := by
    rintro _ _ _ _ rfl
    contradiction
  by_cases easy : simple op
  · rw [simpleStep easy noCall left,simpleStep easy noCall right]
    cases s with
    | at_ _ saved =>
      apply Results.taken
      intro e hit
      cases bit : e.ok
      · have fail := (runOp_outcome hit).resolve_left (by simp [bit])
        exact ⟨.active (.at_ (no (rejected scope isPlain fail)) saved),rfl⟩
      · exact ⟨.active (.at_ yes saved),rfl⟩
  have declined := no (complex scope isPlain easy)
  have one := Machine.advance_primitive (p := p) (policy := policy) (stack := a.stack) (m := w.memory) left noCall
  have two := Machine.advance_primitive (p := q) (policy := policy) (stack := b.stack) (m := w.memory) right noCall
  cases s with
  | @at_ a b _ _ _ _ _ _ _ _ site saved =>
    dsimp only at one two left right
    clear no noCall
    cases op
    case' neg.at_.reserve buf cap => by_cases owner : (b.decl.slots[buf]!.ty == Ty.owner) = true
    all_goals try contradiction
    all_goals
      rw [Scheduler.advanceFrame,Scheduler.advanceFrame,hit left,hit right,one,two]
      dsimp only [Scheduler.allocation?]
      simp only [bind_assoc,pure_bind,site.header.type]
      try simp only [owner,Bool.false_eq_true,↓reduceIte]
      repeat' first
        | exact ⟨.active (.at_ declined saved),rfl⟩
        | exact ⟨.active (.at_ yes saved),rfl⟩
        | apply Results.shared; intro e
        | simp only [pure_bind]
        | split

end Vive.Compiler.Correspondence.Scheduling
