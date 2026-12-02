-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Cell
import Vive.Core.Reference.Interleaving.Receipts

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

open Interleaving.Hosted

def posted {r : Request p a} (port : Port r.callee.decl) (key : UInt64) (out : Effect) : Posting :=
  let i := r.xs[port.position]!
  ⟨key,port.role,port.element,a.frame.slots[i]!, (r.resume out).frame.slots[i]!⟩

/-- The host and the resumed worker observe exactly the same transfer.
    Argument positioning and uniqueness are supplied by the scheduler's
    certificate. In particular, a descriptor cannot be overwritten by a
    repeated actual or by restoration of a byte parent. -/
theorem agrees {r : Request p a} (port : Port r.callee.decl) (key : UInt64)
    (receipt : Receipt driver r m host out final) :
    posted port key out = port.post key r.actual out.slots := by
  let j := port.position
  let i := r.xs[j]!
  have start := (receipt.exchange port.formal port.typed).1
  have atBuf := List.getElem?_eq_some_iff.mp port.formal
  obtain ⟨inside,eq⟩ := atBuf
  have routed := r.routed.2 ⟨j,inside⟩ (by simp [j,eq,port.typed])
  have bound : j < r.xs.length := r.routed.1.symm ▸ inside
  have arg : r.xs[j]? = some i := by simp [i,bound]
  have last : i ∉ r.xs.drop (j+1) := by
    have layout : r.xs.take j ++ i :: r.xs.drop (j+1) = r.xs := by
      rw [show i = r.xs[j] by simp [i,bound],← List.drop_eq_getElem_cons bound,List.take_append_drop]
    have once : r.xs.count i = 1 := routed.1
    rw [← layout,List.count_append,List.count_cons_self] at once
    exact List.count_eq_zero.mp (by omega)
  have returned : (r.resume out).frame.slots[i]! = out.slots[j]! := by
    rw [CallInventory.value_eq_join,Request.resume]
    simp only
    rw [resume_whole r.prepared arg last (r.bounds i (List.mem_of_getElem? arg)) routed.2]
    rfl
  dsimp only [posted, Port.post]
  rw [start, returned]

end Vive.Core.Reference.Provider.Shared
