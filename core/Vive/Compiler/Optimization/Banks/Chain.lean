-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Tree

/-! The active frame and all of its callers agree on their physical
slots, grants and bank identities. A method can participate in a
recursive component when the candidate closes over all call sites. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}

theorem Callee.incoming (c : Callee p q env (name,xs.length)) (passed : Binding env tgt pc full name xs) :
    Inward xs full (env.bound c.after) := by simpa only [Methods.bound,c.label] using passed.2.1

theorem Callee.outgoing (c : Callee p q env (name,xs.length)) (passed : Binding env tgt pc full name xs) :
    Outward xs (env.bound c.after) (env.bound tgt) := by simpa only [Methods.bound,c.label] using passed.2.2.1

theorem Callee.installed (c : Callee p q env (name,xs.length)) (passed : Binding env b.proc pc full name xs)
    (old : Match env policy a.proc b.proc pc full s ls rs) :
    Correspondence.Frame.Homes.Holds (env.worker c.after.decl.name).seed (entrySlots c.before (gatherArgs s xs)) := by
  have proof := ((env.worker name).check (knowledge env b.proc pc) xs []).get passed.2.2.2
  rw [c.label]
  exact proof.down old.history.observed.words (prepare_empty s xs)

theorem Chain.returning (path : Chain env policy base inner a b) (current : Match env policy a.proc b.proc pc full s ls rs)
    (start_ : a.proc.code[pc]? = some (.ret ok)) (end_ : b.proc.code[pc]? = some (.ret ok))
    (post : Post ⟨env,inner⟩ b.proc full (.ret ok)) :
    Couple env policy base (tick p cfg policy i (state a pc s held ls w)) (tick q cfg policy j (state b pc s held rs w)) := by
  cases path with
  | root body =>
    simp only [Context.root] at start_ end_
    rw [ret_tick start_,ret_tick end_]
    apply Couple.tree
    apply Tree.done current.same
    intro bound eq
    unfold due at eq
    split at eq <;> try contradiction
    cases eq
    obtain ⟨mask,allowed⟩ := post (by assumption) _ rfl
    exact ⟨current.fresh.widen mask,allowed⟩
  | push prev prior site body status back =>
    simp only [Context.call] at start_ end_
    rw [resume_tick start_,resume_tick end_]
    cases (rejoin _ _ _).toOption with
    | none => exact .error
    | some h => exact prev.matching (.next (prior.resume site (status current.seen end_) current.same (current.fresh.widen (post rfl _ rfl).1) back))

theorem Chain.entering (path : Chain env policy base inner a b) (links : Linked p q env)
    (current : Match env policy a.proc b.proc pc full s ls rs)
    (start_ : a.proc.code[pc]? = some ins) (end_ : b.proc.code[pc]? = some out)
    (call : Invocation ⟨env,inner⟩ a.proc b.proc pc full ins out) :
    Couple env policy base (tick p cfg policy i (state a pc s held ls w)) (tick q cfg policy j (state b pc s held rs w)) := by
  unfold Invocation at call
  split at call <;> try contradiction
  obtain ⟨rfl,passed,grant,trailing⟩ := call
  obtain ⟨worker⟩ := links _ passed.1
  have layout := worker.accepted.layout
  have cut : Capabilities.callCut a.proc pc worker.before.decl = Capabilities.callCut b.proc pc worker.after.decl := by
    simp only [Capabilities.callCut,Correspondence.Scheduling.metadata_eq,grant,layout.2.2.2.1]
  rw [call_tick start_ worker.source worker.ordinary.1,call_tick end_ worker.target worker.ordinary.2]
  simp only [Correspondence.Scheduling.metadata_eq,cut,trailing,←locals layout,←Correspondence.Link.entrySlots_eq layout]
  cases (partition _ held).toOption with
  | none => exact path.matching .error
  | some h =>
    obtain ⟨_,_⟩ := h
    exact (path.push current end_ worker.accepted worker.permitted (worker.outgoing passed)).matching (.next (current.enter (worker.incoming passed) (worker.installed passed current) layout worker.arity))

end Vive.Compiler.Optimization.Banks
