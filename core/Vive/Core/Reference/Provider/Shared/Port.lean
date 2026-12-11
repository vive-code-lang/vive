-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Cell

namespace Vive.Core.Reference.Provider.Shared

/-- Use declared effects, not the procedure name or C symbol. -/
def Role.read? (c : Effects.Provider) : Option Role :=
  match c.wait with
  | .newLock => some .create
  | .lock => some .acquire
  | .unlock => some .release
  | .immediate => if c.effect == "shared.close" then some .close else none
  | _ => none

structure Port (d : Proc) where
  contract : Effects.Provider
  role : Role
  handle : Nat
  position : Nat
  buffer : Slot
  element : Ty
  effect : d.providerEffect = some contract
  action : Role.read? contract = some role
  resource : contract.slot = some handle
  different : position ≠ handle
  formal : d.args[position]? = some buffer
  typed : buffer.ty = .buf element
  direction : buffer.live = role.sends
  sole : ∀ i : Fin d.args.length, (d.args[i].ty matches .buf _) → i.val = position

/-- A transfer with a single descriptor and a declared lock identity. -/
def port? (d : Proc) : Option (Port d) := do
  guard (d.foreignMode == .transport)
  match effect : d.providerEffect with
  | none => none
  | some c =>
    match role : Role.read? c, key : c.slot with
    | some k, some i =>
      let handle ← d.args[i]?
      guard (handle.ty == .word && (if c.fresh then !handle.live && d.liveOnExit true handle else handle.live))
      let j ← d.args.findIdx? fun s => s.ty matches .buf _
      match formal : d.args[j]? with
      | none => none
      | some s =>
        match ty : s.ty with
        | .buf t =>
          if shape : j ≠ i ∧ s.live = k.sends ∧ ∀ a : Fin d.args.length, (d.args[a].ty matches .buf _) → a.val = j then
            return ⟨c,k,i,j,s,t,effect,role,key,shape.1,formal,ty,shape.2.1,shape.2.2⟩
          else none
        | _ => none
    | _,_ => none

def Port.key? (port : Port d) (args : Slots) (out : Effect) : Option UInt64 := do
  let event ← observe d [] port.contract args out
  let some (.word k) := event.resource | none
  return k

def Port.post (port : Port d) (key : UInt64) (args result : Slots) : Posting :=
  ⟨key,port.role,port.element,args[port.position]!,result[port.position]!⟩

/-- A host obligation on the raw arguments and posted descriptor only.
    A waiting, refusing or unrelated call leaves logical custody alone. -/
def accepts (d : Proc) (args : Slots) (out : Effect) (before after : Bank) : Prop :=
  if out.ok then
    match port? d with
    | none => after = before
    | some port => ∃ id, port.key? args out = some id ∧ (port.post id args out.slots).moves before after
  else after = before

end Vive.Core.Reference.Provider.Shared
