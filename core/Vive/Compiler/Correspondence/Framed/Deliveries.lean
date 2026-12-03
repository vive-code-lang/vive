-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Placements
import Vive.Compiler.Correspondence.Framed.Invocations

/-! Resolve a named call result to its formal position, the actual
    slot that receives the reply, any staging copy and the destination
    in the caller. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)
open Frame.Order (Carried)

structure Delivery where
  pos : Nat
  slot : Nat
  saved : Nat
  target : Nat
  captureAt : Nat
  sendAt : Nat

namespace Delivery

private def copyAt (p : Frame.Order.Program) (first last src dst : Nat) :=
  if src = dst then first else ((List.range' first (last-first)).find? fun i =>
    match p.read i with
    | some (.step op ..) => decide (Lifetime.Copy op (.reg src) (.reg dst))
    | _ => false).getD last

def position (sig : Source.Signature) (key : String) :=
  sig.formals.findIdx? (·.name == key)

def resolve (p : Frame.Order.Program) (inv : Invocation) (sig : Source.Signature) (first last : Nat)
    (result : CallResult) : Result Delivery := do
  let some pos := position sig result.formal | throw s!"missing result formal '{result.formal}'"
  let some slot := inv.args[pos]? | throw s!"missing result actual {pos}"
  let .reg saved ← Capture.operand p.script result.held | throw "unnamed result storage"
  let .reg target ← Capture.operand p.script result.destination | throw "unnamed result target"
  let mid := copyAt p first last slot saved
  let send := if saved = target then last else copyAt p mid last saved target
  return ⟨pos,slot,saved,target,mid,send⟩

def Bound (d : Delivery) (s : Frame.Script) (i : Invocation) (sig : Source.Signature) (r : CallResult) :=
  (sig.formals[d.pos]?).map Source.Formal.name = some r.formal ∧ i.args[d.pos]? = some d.slot ∧
    Capture.operand s r.held = .ok (.reg d.saved) ∧ Capture.operand s r.destination = .ok (.reg d.target)

theorem resolve_bound (hit : resolve p inv sig first last r = .ok d) : d.Bound p.script inv sig r := by
  unfold resolve at hit
  split at hit
  · rename_i pos index
    split at hit
    · rename_i source actual
      obtain ⟨saved,h,rest⟩ := Result.bind_ok hit
      cases saved with
      | lit w => contradiction
      | reg _ =>
        obtain ⟨dst,target,eq⟩ := Result.bind_ok rest
        cases dst with
        | lit w => contradiction
        | reg k =>
          cases eq
          refine ⟨?_,actual,h,target⟩
          obtain ⟨bound,key,_⟩ := List.findIdx?_eq_some_iff_getElem.mp index
          simpa [List.getElem?_eq_getElem bound] using key
    · contradiction
  · contradiction

def location (d : Delivery) (i : Nat) :=
  if i ≤ d.captureAt then d.slot else if i ≤ d.sendAt then d.saved else d.target

abbrev Valid (d : Delivery) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (first last : Nat) :=
  d.slot < q.decl.slots.length ∧ d.slot ∉ inv.args.drop (d.pos+1) ∧ d.location first = d.slot ∧
    d.location last = d.target ∧ Frame.Order.Holds p q first last d.location

theorem Valid.received {d : Delivery} (v : d.Valid p q inv first last)
    (position : inv.args[d.pos]? = some d.slot) (width : (slots : Slots).size = q.decl.slots.length) (reply : Slots) :
    (restoreArgs (moveArgs slots inv.args) inv.args reply)[d.slot]? = some reply[d.pos]! := by
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp position
  have parts : inv.args.take d.pos ++ d.slot :: inv.args.drop (d.pos+1) = inv.args := by
    rw [←hit,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  have ok := Range.restore_last_actual (moveArgs slots inv.args) reply (inv.args.take d.pos) (inv.args.drop (d.pos+1))
    d.slot (by rw [moveArgs_size,width]; exact v.1) v.2.1
  simpa [parts,List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)] using ok

theorem Valid.delivered {d : Delivery} (v : d.Valid p q inv first last)
    (seen : Frame.Order.Arrived p q policy first last start last out) : liveAt out d.target = liveAt start d.slot := by
  have observed := seen.2.2 _ v.2.2.2.2.carried
  simpa [v.2.2.1,v.2.2.2.1] using observed

end Delivery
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

def Route (xs : CallOutputs) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first : Nat) :=
  ∃ last, Capture.lookup p.script xs.first = .ok first ∧ Capture.lookup p.script xs.last = .ok last ∧
    Passage p first last ∧ xs.Transfers p q inv sig first last

private def transfer (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) (r : CallResult) :
    Result (PLift (∃ d : Delivery, d.Bound p.script inv sig r ∧ d.Valid p q inv first last)) := do
  match found : Delivery.resolve p inv sig first last r with
  | .error e => throw e
  | .ok d =>
    if h : d.Valid p q inv first last then return ⟨d,Delivery.resolve_bound found,h⟩
    else throw s!"result '{r.formal}' differs on publication to '{r.destination}'"

private def all (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (sig : Source.Signature) (first last : Nat) :
    (rs : List CallResult) → Result (PLift (∀ r ∈ rs, ∃ d : Delivery, d.Bound p.script inv sig r ∧ d.Valid p q inv first last))
  | [] => .ok ⟨by simp⟩
  | r::rs => do
    let head ← transfer p q inv sig first last r
    let rest ← all p q inv sig first last rs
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
          let proof ← all p q inv sig first last (effective xs.places)
          return ⟨last,h ▸ hit,at_,advances,proof.down⟩
        else throw "publication leaves the result interval"
    else throw s!"return reaches position {first} before publication at {pc}"

def resume (p : Frame.Order.Program) (inv : Invocation) : Option Nat := do
  let .step (.call ..) next _ ← p.read inv.pc | none
  return next

def Valid (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :=
  ∀ first, resume p inv = some first → plan.success.Route p q inv plan.signature first

def check (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) :
    Result (PLift (Valid plan p q inv)) := do
  match pos : resume p inv with
  | none => return ⟨by simp [Valid,pos]⟩
  | some first =>
    let v ← plan.success.route p q inv plan.signature first
    return ⟨by simpa [Valid,pos] using v.down⟩

end CallOutputs

end Vive.Compiler.Correspondence.Framed
