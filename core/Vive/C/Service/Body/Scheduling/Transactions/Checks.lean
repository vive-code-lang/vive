-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Owners
import Vive.C.Service.Body.Scheduling.Shield
import Vive.C.Service.Body.Scheduling.Resolution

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

private def delivered (test : Bool → α → Bool) : Effect α → Bool
  | .submit f => test false (f false false) && test false (f false true) && test true (f true false) && test true (f true true)
  | e => every (fun v => test false v && test true v) e

private theorem actual (cfg : RunOptions) (ok : delivered test e) : test cfg.deliver (e.run cfg) := by
  unfold delivered at ok
  split at ok
  · simp only [Effect.run]
    cases cfg.deliver <;> cases cfg.ack <;> simp_all
  · have works := run_ok (cfg := cfg) ok
    have both := Bool.and_eq_true_iff.mp works
    cases cfg.deliver <;> simp_all

private def transition (s : State) (e : Mark) (b : Bool) : Option Turn → Bool
  | some turn => decide (Follows e {deliver := b} (turn.apply s))
  | none => true

def check (defs : Definitions) (writers : List String) (s : State) (b : Bool) : Bool :=
  s.1.selectors.all fun i =>
    let m := mark s i
    decide (Held writers m) && delivered (transition s m) (visit defs i b s.2 s.1)

def monitor (defs : Definitions) : Goal :=
  let writes := users defs
  ⟨fun _ => true, fun s => decide (Coherent (view s.2)) && (check defs writes s true && check defs writes s false)⟩

def Rule (defs : Definitions) (s : State) := ∀ cfg i b t,
  (step defs i b s).run cfg = some t → Held (users defs) (mark s i) ∧ Follows (mark s i) cfg t

theorem sound (ok : (monitor defs).always s) : Coherent (view s.2) ∧ Rule defs s := by
  obtain ⟨safe,checks⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true safe,fun cfg i b t got => ?_⟩
  have use_ : check defs (users defs) s b := by cases b <;> simp_all
  obtain ⟨j,mem,eq,_,path⟩ := representative_path (defs := defs) (started := b) (w := s.2) s.1 i
  have same : mark s j = mark s i := by simp only [mark,path]
  have ok := List.all_eq_true.mp use_ j mem
  simp only [same,eq,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1,?_⟩
  have trans := actual cfg ok.2
  rw [step,Effect.run_map] at got
  obtain ⟨turn,ran,rfl⟩ := Option.map_eq_some'.mp got
  rw [ran] at trans
  have hit : Follows (mark s i) {deliver := cfg.deliver} (turn.apply s) := of_decide_eq_true trans
  exact hit

end Vive.C.Service.Body.Scheduling.Transactions
