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

theorem Binding.transport (c : Binding p q op)
    (h : accepts c.body.callee.decl (op.raw id item false) out before after) :
    op.transfers c.element id item out before after := by
  unfold accepts at h
  unfold Operation.transfers
  by_cases ok : out.ok
  rotate_left
  · simpa [ok] using h
  simp only [ok,if_true] at h ⊢
  have link := c.port
  rw [←link]
  cases sel : port? c.body.callee.decl with
  | none => simpa [sel] using h
  | some port =>
    rw [sel] at h link
    obtain ⟨key,actual,moves⟩ := h
    obtain ⟨pos,fresh⟩ := route_key (op := op) link.symm
    change port.handle = 0 at pos
    change port.contract.fresh = false at fresh
    have identified : port.key? (op.raw id item false) out = some id := by
      simp [Port.key?,Provider.observe,port.resource,pos,fresh,key_at,word]
    cases Option.some.inj (actual.symm.trans identified)
    exact moves

/-- The linked port publishes through its own declared ABI and obeys
    the same raw transfer contract used by the hosted scheduler. -/
structure Supply (c : Binding p q op) (oracle : Oracle σ) (bank : σ → Bank)
    (id : UInt64) (item : Value) : Prop where
  publish : ∀ m h out k, oracle (.external op.symbol) (op.raw id item false) m h out k →
    Dialogue.Published c.body.callee.decl (op.raw id item false) out.ok out.slots
  send : ∀ m h out k, oracle (.external op.symbol) (op.raw id item false) m h out k →
    accepts c.body.callee.decl (op.raw id item false) out (bank h) (bank k)

end Vive.Core.Reference.Library.SharedCell
