-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Deliveries

/-! Both logical call exits publish bound results and dispose of
    unbound fresh results before resuming their continuations. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference

namespace CallOutputs
open Frame.Order (Passage)

/-- Writing the same destination again, including the conventional
    throwaway place, replaces the preceding result there. -/
def effective : List CallResult → List CallResult
  | [] => []
  | r::rs => if r.destination ∈ rs.map CallResult.destination then effective rs else r :: effective rs

theorem effective_last (pre post : List CallResult) (last : r.destination ∉ post.map CallResult.destination) :
    r ∈ effective (pre ++ r::post) := by
  induction pre with
  | nil => simp [effective,last]
  | cons x pre ih =>
    simp only [List.cons_append,effective]
    split
    · exact ih
    · exact .tail _ ih

def Transfers (xs : CallOutputs) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) :=
  ∀ r ∈ effective xs.places, ∃ d : Delivery, d.Bound p.script inv sig r ∧ d.Valid p q inv first last

def Released (xs : CallOutputs) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) :=
  ∀ r ∈ xs.drops, ∃ d : Delivery, d.Bound p.script inv sig r.binding ∧ d.Disposed p q first last

def Route (xs : CallOutputs) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first : Nat) :=
  ∃ last, Capture.lookup p.script xs.first = .ok first ∧ Capture.lookup p.script xs.last = .ok last ∧
    Passage p first last ∧ xs.Transfers p q inv sig first last ∧ xs.Released p q inv sig first last

private def transfer (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) (r : CallResult) :
    Result (PLift (∃ d : Delivery, d.Bound p.script inv sig r ∧ d.Valid p q inv first last)) := do
  match found : Delivery.resolve p inv sig first last r with
  | .error e => throw e
  | .ok d =>
    if h : d.Valid p q inv first last then return ⟨d,Delivery.resolve_bound found,h⟩
    else throw s!"result '{r.formal}' differs on publication to '{r.destination}'"

private def discard (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) (r : Dropped) :
    Result (PLift (∃ d : Delivery, d.Bound p.script inv sig r.binding ∧ d.Disposed p q first last)) := do
  match found : Delivery.resolve p inv sig first last r.binding with
  | .error e => throw e
  | .ok d =>
    if h : d.Disposed p q first last then return ⟨d,Delivery.resolve_bound found,h⟩
    else throw s!"unbound result '{r.formal}' lacks disposal"

private def all {P : α → Prop} (check : (a : α) → Result (PLift (P a))) : (xs : List α) → Result (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | r :: rs => do
    let head ← check r
    let rest ← all check rs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,rest.down⟩⟩

def route (xs : CallOutputs) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first : Nat) : Result (PLift (xs.Route p q inv sig first)) := do
  match hit : Capture.lookup p.script xs.first with
  | .error e => throw e
  | .ok pc =>
    if h : pc = first then
      match at_ : Capture.lookup p.script xs.last with
      | .error e => throw e
      | .ok last =>
        if advances : Passage p first last then
          let proof ← all (transfer p q inv sig first last) (effective xs.places)
          let drops ← all (discard p q inv sig first last) xs.drops
          return ⟨last,h ▸ hit,at_,advances,proof.down,drops.down⟩
        else throw "publication leaves the result interval"
    else throw s!"return reaches position {first} before publication at {pc}"

def resume (p : Frame.Order.Program) (inv : Invocation) (ok : Bool) : Option Nat := do
  let .step (.call ..) yes no ← p.read inv.pc | none
  return if ok then yes else no

def Required (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (ok : Bool) :=
  ∀ xs first, plan.outputs ok = some xs → resume p inv ok = some first → xs.Route p q inv plan.signature first

abbrev Valid (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :=
  ∀ ok, Required plan p q inv ok

private def checkRoute (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (ok : Bool) : Result (PLift (Required plan p q inv ok)) := do
  match pos : resume p inv ok with
  | none => return ⟨by simp [Required,pos]⟩
  | some first =>
    match output : plan.outputs ok with
    | none => return ⟨by simp [Required,output]⟩
    | some xs =>
      let v ← xs.route p q inv plan.signature first
      return ⟨by simpa [Required,pos,output] using v.down⟩

def check (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :
    Result (PLift (Valid plan p q inv)) := do
  let accept ← checkRoute plan p q inv true
  let refuse ← checkRoute plan p q inv false
  return ⟨fun ok => Bool.casesOn ok refuse.down accept.down⟩

end CallOutputs

end Vive.Compiler.Correspondence.Framed
