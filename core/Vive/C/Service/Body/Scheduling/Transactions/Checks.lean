-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Owners
import Vive.C.Service.Body.Scheduling.Edges

/-!
# Checking the transaction ledger at each native turn

Verify the unique holder, application bound and receipt value at
every reached state. For each possible next selector and startup
decision, compare the physical fields against the projection of
its statement. The submission effect carries both transport bits.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

def Coherent (s : Snapshot) :=
  s.applied.toNat ≤ 1 ∧ (s.receipt.isSome → s.receipt = some (if s.applied = 0 then "abort" else "finish"))
instance : Decidable (Coherent s) := by unfold Coherent; infer_instance

def Follows (e : Mark) (cfg : RunOptions) (z : State) :=
  view z.2 = e.after cfg ∧ (e.receipt.isSome → e.before.receipt = none)
instance : Decidable (Follows e cfg z) := by unfold Follows; infer_instance

/-- An unrelated statement retains the ledger without consulting
    delivery or needing the enclosing transaction owner. -/
private def check (writers : List String) (s : State) (lane : Path) (_ : Bool) : Edges.Check :=
  match (statement (s.1.locate lane)).bind action with
  | none => .fixed fun t => decide (view t.2 = view s.2)
  | some _ =>
    let m := locate s lane
    .deliver fun b t => decide (Held writers m ∧ Follows m {deliver := b} t)

def checks (defs : Definitions) : Monitor where
  before s := decide (Coherent (view s.2))
  turn := Edges.onPath (check (users defs))

def monitor (defs : Definitions) : Goal := (checks defs).goal defs

def Rule (defs : Definitions) (s : State) := ∀ cfg i b t,
  (step defs i b s).run cfg = some t → Held (users defs) (mark s i) ∧ Follows (mark s i) cfg t

theorem sound (ok : (monitor defs).always s) : Coherent (view s.2) ∧ Rule defs s := by
  obtain ⟨safe,checks⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true safe,fun cfg i b t got => ?_⟩
  have hit := Edges.sound checks got
  unfold check at hit
  split at hit
  · rename_i absent
    have retained : view t.2 = view s.2 := of_decide_eq_true hit
    simp [mark,locate,Held,Mark.touches,Follows,Mark.receipt,Mark.after,Mark.delivered,absent,retained]
    rfl
  · exact of_decide_eq_true hit

end Vive.C.Service.Body.Scheduling.Transactions
