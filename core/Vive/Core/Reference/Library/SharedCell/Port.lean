-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.ABI
import Vive.Core.Reference.Provider.Shared.Schedule

/-! Connect a selected public handler to the shared bank using the actual
    provider's declared role, descriptor slot, key and element type. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider (Oracle)
open Provider.Shared (Role Port Bank Posting port? accepts)

structure Route where
  role : Role
  position : Nat
  element : Ty
  key : Nat := 0
  fresh : Bool := false
  deriving DecidableEq

def Route.ofPort (port : Port d) : Route :=
  ⟨port.role,port.position,port.element,port.handle,port.contract.fresh⟩

def Operation.route (op : Operation) (element : Ty) : Option Route :=
  match op with
  | .lock _ => some {role := .acquire,position := 2,element}
  | .unlock => some {role := .release,position := 1,element}
  | .close => some {role := .close,position := 1,element}
  | _ => none

structure Binding (p : Checked) (q : CheckedProc) (op : Operation) where
  body : Client p q op
  element : Ty
  profile : Dialogue.abi body.callee.decl = op.profile
  port : (port? body.callee.decl).map Route.ofPort = op.route element

def bind? (p : Checked) (q : CheckedProc) (op : Operation) : Option (Binding p q op) := do
  let body ← inspect? p q op
  let port := port? body.callee.decl
  let element := port.elim .word (·.element)
  if h : Dialogue.abi body.callee.decl = op.profile ∧ port.map Route.ofPort = op.route element then
    return ⟨body,element,h.1,h.2⟩
  none

def Route.post (route : Route) (id : UInt64) (args slots : Slots) : Posting :=
  ⟨id,route.role,route.element,args[route.position]!,slots[route.position]!⟩

def Operation.transfers (op : Operation) (ty : Ty) (id : UInt64) (item : Value) (out : Effect)
    (before after : Bank) :=
  if out.ok then
    match op.route ty with
    | none => after = before
    | some path => (path.post id (op.raw id item false) out.slots).moves before after
  else after = before

variable {id : UInt64} {op : Operation}

private theorem route_key (h : op.route ty = some r) : r.key = 0 ∧ r.fresh = false := by
  cases op <;> cases h <;> exact ⟨rfl,rfl⟩

private theorem key_at (op : Operation) : (op.raw id item false)[0]! = word id := by cases op <;> rfl

def Route.identity (r : Route) (args slots : Slots) := if r.fresh then slots[r.key]! else args[r.key]!

theorem Route.transfers {r : Route} (linked : (port? d).map Route.ofPort = some r)
    (yes : out.ok) (key_ : r.identity args out.slots = word id)
    (h : accepts d args out before after) :
    (r.post id args out.slots).moves before after := by
  obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some'.mp linked
  simp only [accepts,chosen,yes,if_true] at h
  obtain ⟨key,actual,moves⟩ := h
  have identity_ : p.key? args out = some id := by
    change (if p.contract.fresh then out.slots[p.handle]! else args[p.handle]!) = word id at key_
    simp [Port.key?,Provider.observe,p.resource,yes,key_,word]
  cases Option.some.inj (actual.symm.trans identity_)
  exact moves

theorem Binding.transport (c : Binding p q op)
    (h : accepts c.body.callee.decl (op.raw id item false) out before after) :
    op.transfers c.element id item out before after := by
  unfold Operation.transfers
  by_cases ok : out.ok
  rotate_left
  · simpa [accepts,ok] using h
  rw [if_pos ok]
  cases link : op.route c.element with
  | none =>
    have gone : port? c.body.callee.decl = none := by simpa using c.port.trans link
    simpa [accepts,ok,gone] using h
  | some route =>
    obtain ⟨pos,fresh⟩ := route_key link
    exact Route.transfers (c.port.trans link) ok (by simp [Route.identity,fresh,pos,key_at]) h

/-- The linked port publishes through its own declared ABI and obeys
    the same raw transfer contract used by the hosted scheduler. -/
structure PortLaw (d : Proc) (symbol : String) (args : Slots) (oracle : Oracle σ) (bank : σ → Bank) : Prop where
  publish : ∀ m h out k, oracle (.external symbol) args m h out k → Dialogue.Published d args out.ok out.slots
  send : ∀ m h out k, oracle (.external symbol) args m h out k → accepts d args out (bank h) (bank k)

abbrev Supply (c : Binding p q op) (oracle : Oracle σ) (bank : σ → Bank) (id : UInt64) (item : Value) :=
  PortLaw c.body.callee.decl op.symbol (op.raw id item false) oracle bank

end Vive.Core.Reference.Library.SharedCell
