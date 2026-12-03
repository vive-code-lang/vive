-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Frames

/-! The active frame and all of its callers agree on their physical
slots, grants and bank identities. A method can participate in a
recursive component when the candidate closes over all call sites. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)

/-- Every suspended pair was at a checked call of the active worker.
The relation remembers its pre-call slot array and bank vectors to
justify the ordered handoff when the callee returns. -/
inductive Chain (policy : RunPolicy) (names : Methods) : Bool → Context → Context → Prop where
  | root {a b : CheckedProc} (body : Body a b ⟨names,false⟩) : Chain policy names false a b
  | push {a b : Context} {c d : CheckedProc} (prev : Chain policy names inner a b)
      (prior : Match policy a.proc b.proc pc mask s ls rs)
      (site : b.proc.code[pc]? = some (.step (.call name types args []) y n))
      (body : Body c d ⟨names,true⟩) :
      Chain policy names true (a.call c pc s args y n cut kept ls tail) (b.call d pc s args y n cut kept rs tail)

variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}

theorem Chain.code (path : Chain policy names inner a b) : Body a.proc b.proc ⟨names,inner⟩ := by
  cases path <;> assumption

abbrev Whole (names : Methods) (policy : RunPolicy) : Rel :=
  fun _ _ source target => ∃ inner a b, Chain policy names inner a b ∧ Related policy a b source target

theorem Chain.matching (path : Chain policy names inner a b) (work : Related policy a b left right) :
    Whole names policy i j left right := ⟨_,_,_,path,work⟩

theorem Whole.result (paired : Whole names policy i j before after) : observe Banks.result before = observe Banks.result after := by
  obtain ⟨_,_,_,_,h⟩ := paired
  exact h.result

theorem Certificate.initial (ok_ : Certificate p q root) (arity : input.size = ok_.before.decl.args.length) :
    Whole ok_.methods policy 0 0 (some (boot ok_.before input prior mem 17)) (some (boot ok_.after input prior mem 17)) :=
  (Chain.root ok_.accepted).matching (start ok_.accepted arity)

theorem Chain.returning (path : Chain policy names inner a b) (current : Match policy a.proc b.proc pc full s ls rs)
    (start_ : a.proc.code[pc]? = some (.ret ok)) (end_ : b.proc.code[pc]? = some (.ret ok))
    (post : Post ⟨names,inner⟩ full (.ret ok)) :
    Whole names policy (i+1) (j+1) (tick p cfg policy i (state a pc s held ls w)) (tick q cfg policy j (state b pc s held rs w)) := by
  cases path <;> simp only [Context.call,Context.root] at start_ end_
  case root body =>
    rw [ret_tick start_,ret_tick end_]
    exact (Chain.root body).matching (.done current.same)
  case push prev prior site body =>
    have nil : full = [] := post rfl rfl
    rw [resume_tick start_,resume_tick end_]
    cases (rejoin _ _ _).toOption with
    | none => exact prev.matching .error
    | some h => exact prev.matching (.next (prior.resume site current.same (nil ▸ current.fresh)))

theorem Chain.entering (path : Chain policy names inner a b) (links : Linked p q names)
    (current : Match policy a.proc b.proc pc full s ls rs)
    (start_ : a.proc.code[pc]? = some ins) (end_ : b.proc.code[pc]? = some out)
    (call : Invocation ⟨names,inner⟩ a.proc b.proc pc full ins out) :
    Whole names policy (i+1) (j+1) (tick p cfg policy i (state a pc s held ls w)) (tick q cfg policy j (state b pc s held rs w)) := by
  unfold Invocation at call
  split at call <;> try contradiction
  obtain ⟨rfl,member,passed,grant,trailing⟩ := call
  obtain ⟨worker⟩ := links _ member
  have layout := worker.accepted.layout
  have cut : Capabilities.callCut a.proc pc worker.before.decl = Capabilities.callCut b.proc pc worker.after.decl := by
    simp only [Capabilities.callCut,Correspondence.Scheduling.metadata_eq,grant,layout.2.2.2.1]
  rw [call_tick start_ worker.source worker.ordinary.1,call_tick end_ worker.target worker.ordinary.2]
  simp only [Correspondence.Scheduling.metadata_eq,cut,trailing,←locals layout,←Correspondence.Link.entrySlots_eq layout]
  cases (partition _ held).toOption with
  | none => exact path.matching .error
  | some h =>
    obtain ⟨_,_⟩ := h
    exact (path.push current end_ worker.accepted).matching (.next (current.enter passed layout worker.arity))

end Vive.Compiler.Optimization.Banks
