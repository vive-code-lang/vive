-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Operands
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Fork

/-! At the three protected source positions, expose the complete
    invocation and the claims written on its own arm of the
    parallel expression. Both right outcomes use the same list. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Source (Invocation)

inductive Position where
  | left
  | right (success : Bool)
  deriving DecidableEq

def Position.index : Position → Nat
  | .left => 1
  | .right true => 2
  | .right false => 3

def Position.input (w : Pair) : Position → Worker
  | .left => w.left
  | .right _ => w.right

def Position.call (q : Plan) (total : Bool) : Position → Invocation
  | .left => q.leftCall total
  | .right ok => q.rightCall total ok

theorem Position.step {q : Plan} (r : Position) : (q.steps total)[r.index]? = some (.invoke (r.call q total)) := by
  cases r with
  | left => rfl
  | right ok => cases ok <;> rfl

theorem Captures.operand (h : Captures p ln w q) (args : Physical p) (total) (pos : Position) :
    (pos.call q total).target = (pos.input w).name ∧ (pos.call q total).binding.grants = Call.grants (pos.input w).args := by
  have edge := h.1
  cases pos with
  | left =>
    exact ⟨congrArg (fun x => x.left.name) edge,(h.workers args total true).1⟩
  | right ok =>
    exact ⟨congrArg (fun x => x.right.name) edge,(h.workers args total ok).2⟩

def InstalledAt (q : Proc) (i : Nat) (source : Worker) (call_ : Invocation) :=
  (∃ row, q.body[i]? = some row ∧ row.content = .invoke call_) ∧
    call_.target = source.name ∧ call_.binding.grants = Call.grants source.args

theorem produced (h : Produced resolve ln (plan p ln w) out) (slot : Physical p) (pos : Position) :
    InstalledAt out (p.body.size + pos.index) (pos.input w) (pos.call (plan p ln w) ln.totalFork) := by
  have input : Captures p ln w (plan p ln w) := plan_iff.mp rfl
  have wr := h.applied pos.step
  rw [input.body] at wr
  exact ⟨wr,input.operand slot _ pos⟩

theorem issued (written : (ln : Line).words = "parallel"::ws)
    (read : Vive.Frontend.Body.appendStatement resolve records p ln = .ok out) (slots : Physical p) :
    ∃ w, Layout ws w ∧ Produced resolve ln (plan p ln w) out ∧
      ∀ (r : Position), InstalledAt out (p.body.size+r.index) (r.input w) (r.call (plan p ln w) ln.totalFork) := by
  obtain ⟨w,layout,emit⟩ := (direct written).mp read
  exact ⟨w,layout,emit,produced emit slots⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
