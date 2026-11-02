-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Encoding
import Vive.Analysis.Bounds
import Vive.Core.Optimize.Inputs

namespace Vive.Core.Optimizer

open Vive.Analysis

/-- An indexed access, measured in elements of its descriptor. Byte layouts can
    require several consecutive elements at one dynamic offset. -/
structure Access where
  owner : Nat
  index : Arg
  width : Nat
  deriving BEq

def Access.ofOp : Op → Option Access
  | .host (.get _ s i) | .load _ s i | .store s i _ => some ⟨s,i,1⟩
  | .byteLoad _ s i layout | .octetLoad _ s i layout | .byteStore s i _ layout => some ⟨s,i,layout.bytes⟩
  | _ => none

def Access.atInstr : Instr → Option Access
  | .step op .. => Access.ofOp op
  | _ => none

/-- Model the registers changed on each exit. An operation without a precise
    write summary still preserves registers absent from its operand footprint. -/
def writes (inputs : InputPlan) (slots : Nat) (op : Op) (ok : Bool) : List Nat :=
  match op with
  | .boolEq .. => []
  | .host h => if ok then h.destination.toList else []
  | .call name _ args _ => inputs.writes name args
  | .choice | .joinStart | .bank (.save ..) | .bank (.views ..) => []
  | .bank (.restore d _) | .protocol (.recvWord _ d) => if ok then [d] else []
  | .clear i => [i]
  | .bank .cleanup => List.range slots
  | .protocol _ => []
  | .alloc d _ | .fromWords d _ | .openSpan d .. | .openSlice d .. | .octetFind d .. =>
    if ok then [d] else []
  | .reserve s _ | .shrinkTo s _ => if ok then [s] else []
  | .capacity d _ | .slen d _ | .scap d _ => [d]
  | _ => match ScalarInputs.written ok op with
    | some changed => changed
    | none => (List.range slots).filter fun i => !SlotUse.disjoint i op

/-- Cell writes preserve the extent. A call writes its actuals at their checked
    indices, including private slots and permutations of the formals. -/
private def headerWrites (inputs : InputPlan) (slots : Nat) (op : Op) (ok : Bool) : List Nat :=
  match op with
  | .store .. | .byteStore .. | .bank (.copy ..) => []
  | _ => writes inputs slots op ok

inductive Observation where
  | extent | cells
  deriving BEq

def effects (p : CheckedProc) (inputs : InputPlan) (observation : Observation) : Bounds.Graph := Id.run do
  let slots := p.decl.slots.toArray
  let owner := fun i => (slots[i]?).any (·.ty == .owner)
  let effect := fun op ok => Id.run do
    let frame := fun (changed : List Nat) => if changed.isEmpty then Bounds.Effect.unchanged else .frame changed
    let system := fun o => Bounds.Effect.system o ok
    match op with
    | .set d a => return system (.set d a)
    | .countZeros .low d a => return system (.ctz d a)
    | .bin fn d a b => return system (.bin fn d a b)
    | .cmp c a b => return system (.test c a b)
    | .move a b => return system (.move a b)
    | .bank o => return system o.model
    | .clear i => return system (.clear i)
    | .alloc d a => return system (.allocate d a)
    | .reserve s a => if owner s then return system (.grow s a)
    | .load d s i => if observation == .extent || owner s then return system (.load d s i)
    | .store s i v => if observation == .extent || owner s then return system (.store s i v)
    | .len d s =>
      if observation == .extent then return .frame [d] (some (.floor s (.reg d)))
    | .fromWords s ws =>
      if ok && observation == .extent then return .frame [s] (some (.length s (UInt64.ofNat ws.length)))
    | .openSpan d _ _ n | .openSlice d _ _ n =>
      if ok && observation == .extent && n != .reg d then return .frame [d] (some (.floor d n))
    | _ => pure ()
    if observation == .extent then
      let changed := headerWrites inputs slots.size op ok
      if let some a := Access.ofOp op then
        if ok && !changed.contains a.owner && CallEffects.keeps changed a.index then
          return .frame changed (some (.access a.owner a.index (a.width-1)))
      return frame changed
    -- Only exclusive word owners participate in payload forwarding. Opaque
    -- effects and writes through a view cannot certify any cached cell value.
    match op with
    | .byteStore .. | .copyFromSlice .. | .store .. => return .unknown
    | .call name _ args _ =>
      if args.any (fun i => (slots[i]?).any (·.ty == .mutbytes)) then return .unknown
      return frame (inputs.writes name args)
    | _ => return frame (writes inputs slots.size op ok)
  return p.code.map fun ins => Instr.edges ins .unchanged effect

end Vive.Core.Optimizer
