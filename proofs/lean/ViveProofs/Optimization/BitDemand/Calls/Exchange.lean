-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Actuals
import ViveProofs.Optimization.BitDemand.Calls.Shared

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open SSA.WordFacts (contextOf)
open Worklist (received taken mask)
open Vive.Core.BitDemand (inputBits outputBits)
variable {p q : CheckedProc} {policy : Policy} {fs : Vive.Core.BitDemand.Formals} {plans : Vive.Core.BitDemand.Plans}

abbrev Policy.demand (pol : Policy) (fs : Vive.Core.BitDemand.Formals) (q : CheckedProc) := (pol.result fs q).1

theorem Policy.solution (pol : Policy) (fs : Vive.Core.BitDemand.Formals) (q : CheckedProc) :
    let out := pol.result fs q
    Worklist.Solution (contextOf q (fs q.decl.name)) pol.inputs (pol.exits q.decl.name) out.1 out.2 :=
  Worklist.solved _ _ _ _

theorem Governed.passing (h : Governed g root fs plans policy) (callee : Worker g q) (call : Calling p q.decl.name args)
    (formal : q.decl.args[i]? = some a) (actual : args[i]? = some b) :
    Within (inputBits q (policy.demand fs q) i a) (received (policy.demand fs p) b) :=
  (h.arguments _ callee _ _ formal).trans (policy.accepts (policy.solution fs p) call actual)

/-- The caller satisfies every observed bit of a live callee input.
This also applies to the pointee of an immutable word reference. -/
theorem Governed.entry (h : Governed g root fs plans policy) (callee : Worker g q) (call : Calling p q.decl.name args)
    (formal : q.decl.args[i]? = some a) (live : a.live) (actual : args[i]? = some b) :
    Within (mask (policy.demand fs q) (.input i)) (received (policy.demand fs p) b) := by
  apply Within.trans _ (h.passing callee call formal actual)
  simp [inputBits,live]
  repeat' first | exact .total | exact .refl | split

def Returns (q : CheckedProc) (ok : Bool) (home : Nat) (v : SSA.Value) :=
  ∃ site ∈ q.graph.sites, site.instruction = .ret ok ∧ ∃ r ∈ site.returns, r.home = home ∧ r.value = v

theorem Policy.ret (policy : Policy) (fs : Vive.Core.BitDemand.Formals) (gives : Returns q ok i v) :
    Within (policy.exits q.decl.name ok i) (taken (policy.demand fs q) v) := by
  obtain ⟨site,mem,ret,_,used,rfl,rfl⟩ := gives
  exact (policy.solution fs q).returned mem ret used

theorem Governed.returning (h : Governed g root fs plans policy) (caller : Worker g p) (callee : Worker g q)
    (call : Calling p q.decl.name args) (actual : args[i]? = some b) (formal : i < q.decl.args.length)
    (gives : Returns q ok i v) :
    Within (outputBits (policy.demand fs p) ok b) (taken (policy.demand fs q) v) :=
  (h.requests p q caller callee _ call _ _ _ formal actual).trans (policy.ret fs gives)

/-- Each restored SSA value needs only bits that the callee retained
at the corresponding successful or refusing return. -/
theorem Governed.restoring (h : Governed g root fs plans policy) (caller : Worker g p) (callee : Worker g q)
    (call : Calling p q.decl.name args) (actual : args[i]? = some b) (formal : i < q.decl.args.length)
    (returns_ : Returns q ok i generated) (assigned : b.output? ok = some v) :
    Within (mask (policy.demand fs p) v) (taken (policy.demand fs q) generated) := by
  have taken_ := h.returning caller callee call actual formal returns_
  cases b with
  | place => contradiction
  | value =>
    unfold SSA.Binding.output? at assigned
    simp only at assigned
    simpa only [outputBits,assigned,Option.elim_some] using taken_

theorem complete_mask (h : Within all m) : m = all := by
  change (-1 : UInt64) &&& m = all at h
  simpa using h

theorem Governed.external (h : Governed g root fs plans policy) (callee : Worker g q)
    (visible : external (selected g root) q.decl.name) (formal : i < q.decl.args.length) (gives : Returns q ok i v) :
    taken (policy.demand fs q) v = all := by
  apply complete_mask
  rw [←h.exposed q callee visible ok i formal]
  exact policy.ret fs gives

theorem Governed.public_exit (h : Governed g q.decl.name fs plans policy) (callee : Worker g q)
    (formal : i < q.decl.args.length) (gives : Returns q ok i v) : taken (policy.demand fs q) v = all := by
  apply h.external callee _ formal gives
  have marked : (selected g q.decl.name).graph.exposed.contains q.decl.name := receives _
  simp [Vive.Core.BitDemand.Calls.external,marked]

end ViveProofs.Optimization.BitDemand.Calls
