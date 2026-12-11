-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.CallIndex

/-! Apply checked call contracts at the instructions of a procedure.
Passes that consume these facts do not need to infer them. -/
namespace Vive.Core

/-- Updates to existing payload cells leave the receiver descriptor intact.
    Other operands of an exchange, for example, can receive new descriptors. -/
def Op.writesPayloadOnly (op : Op) (i : Nat) : Bool := match op with
  | .object (.write s ..) | .store s .. | .byteStore s .. | .exchange s .. | .exchangeField s .. | .swap s .. | .copyWithin s ..
  | .reverseRange s .. | .copyFromSlice s .. | .smoveWithin s .. | .srotate s ..
  | .bank (.copy s ..) => i == s
  | _ => false

/-- Facts supplied by the compilation unit about linked workers and host
    projections. A representation-independent summary assumes a projection
    can run provider code. Native compilation supplies its actual accessor ABI. -/
structure EffectContext where
  admittedFields : Bool := false
  lookup : String → Nat → CallSummary := fun _ => CallSummary.unknown
  isCallback : Array Slot → HostView.Op → Bool → Bool := fun _ _ _ => true
  /-- Extent of a provider's precomputed rows in this compilation unit. -/
  imageCount? : String → Option Nat := fun _ => none

private def primitive (ctx : EffectContext) (slots : Array Slot) (op : Op) (ok : Bool) : Footprint := Id.run do
  let mut e : Footprint := match op with
    | .destination (.claim _ a _) | .destination (.cancel a _) | .destination (.fill a ..) =>
      { writes := if ok then BitMask.bit a else 0 }
    | .destination (.prepare ..) | .alloc .. | .fromWords .. | .cellNew .. | .init .. | .sinit .. | .reserve .. => { allocation := true }
    | .shrinkTo .. => { allocation := true, release := ok }
    | .cellTake .. | .releaseEmpty .. => { release := ok }
    | .drop i => { release := ok && slots[i]!.ty.owns }
    | .scalar _ s => { fpEnvironment := s.arithmetic }
    | .host h => {external := ctx.isCallback slots h ok}
    | .protocol .. | .bank .. | .choice | .joinStart
    | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => { external := true }
    | _ => {}
  e := op.foldOperands e (fun state role i => Id.run do
    let t := slots[i]!.ty
    if t.isScalar then return state
    let m := BitMask.bit i
    let mut f := state
    -- Borrowed reads and updates can inspect payload. Treat descriptor-only
    -- reads conservatively here; scalar expressions remain completely pure.
    if role matches .read | .update | .address | .take then f := {f with reads := f.reads ||| m}
    if ok then
      if role == .update then f := {f with writes := f.writes ||| m}
      if (role matches .write | .take | .clear) || (role == .update && !op.writesPayloadOnly i) then
        f := {f with descriptors := f.descriptors ||| m}
      if t.owns && ((role matches .take | .clear | .write) ||
          (role == .update && !op.writesPayloadOnly i)) then f := {f with ownership := true}
    return f) fun state _ => state
  return e

/-- Coordinates of an effect at a checked instruction. The table of slots
    and the call contracts belong to the caller, including for imported code. -/
structure EffectCursor where
  private ctx : EffectContext
  private inputs : InputPlan
  private slots : Array Slot
  private calls : SSA.Signatures

/-- Map formals to the storage at this call. Changing the occupancy of a
    place changes its descriptor even without a payload write. A window
    formal cannot replace its caller's descriptor. -/
private def EffectCursor.instantiate (c : EffectCursor) (name : String) (args : List Nat)
    (ws : List CallWindow) (exit : Option SSA.Exit) (e : Footprint) : Footprint := Id.run do
  let retained := c.inputs.getD name []
  let formals := c.calls.get! name
  let mut r := {e with reads := 0, writes := 0, descriptors := 0}
  for (a,j) in args.zipIdx do
    let m := BitMask.bit a
    if e.reads.contains j then r := {r with reads := r.reads ||| m}
    if e.writes.contains j then r := {r with writes := r.writes ||| m}
    let changes := e.descriptors.contains j || (!c.slots[a]!.ty.isScalar &&
      exit.any fun side => formals[j]!.input != formals[j]!.occupied side)
    if changes && !retained.contains j && !ws.any (·.position == j) then
      r := {r with descriptors := r.descriptors ||| m}
  return r

private def EffectCursor.onOp? (c : EffectCursor) (op : Op) (exit : SSA.Exit) : Option Footprint :=
  match exit, op with
  | .preflight, .call _ _ _ (_ :: _) => some {}
  | .preflight, _ => none
  | _, .call name _ args ws =>
    let callee := c.ctx.lookup name args.length
    (if exit == .success then callee.success else callee.refusal).map
      (c.instantiate name args ws (some exit))
  | .refusal, _ => if op.canTakeFailure then some (primitive c.ctx c.slots op false) else none
  | .success, _ => some (primitive c.ctx c.slots op true)

def EffectCursor.onOp (c : EffectCursor) (op : Op) (exit : SSA.Exit) : Footprint :=
  (c.onOp? op exit).getD {}

/-- The prefix may include effects on a call path that never returns. The
    successors describe only effects committed on each particular return. -/
structure EffectTransfer where
  next : List (Nat × Footprint) := []
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  deriving Inhabited

def EffectCursor.instruction (c : EffectCursor) : Instr → EffectTransfer
  | .jump dst => {next := [(dst,{})]}
  | .ret _ => {}
  | .fault => {mayFault := true, during := {release := true}}
  | .step op yes no => Id.run do
    let mut next := []
    if let some e := c.onOp? op .success then next := (yes,e) :: next
    if let some e := c.onOp? op .refusal then next := (no,e) :: next
    if let some e := c.onOp? op .preflight then next := (no,e) :: next
    let returns := next.foldl (fun seen edge => seen.join edge.2) ({} : Footprint)
    if let .call name _ args ws := op then
      let s := c.ctx.lookup name args.length
      let during := returns.join (c.instantiate name args ws none s.during)
      return ⟨next,during,s.mayFault,s.mayDiverge⟩
    return {next, during := returns, mayFault := returns.external, mayDiverge := returns.external}

namespace EffectPlan

structure Component where
  members : List CheckedProc
  recursive : Bool

abbrev Accesses := CallIndex (Option ExactAccess)
abbrev Summaries := CallIndex CallSummary

end EffectPlan

structure EffectPlan where
  private order : Thunk (List EffectPlan.Component)
  private procedures : Thunk (Std.HashMap String CheckedProc)
  private accesses : Thunk EffectPlan.Accesses
  private summaries : Thunk EffectPlan.Summaries
  private indices : Thunk ReturnBounds.Index
  private inputs : InputPlan
  private ctx : EffectContext

def EffectPlan.imageCount? (plan : EffectPlan) := plan.ctx.imageCount?

/-- Visit nonrecursive workers in the same callee-first order as their summaries. -/
def EffectPlan.foldAcyclic (plan : EffectPlan) (f : α → CheckedProc → α) (init : α) : α :=
  plan.order.get.foldl (fun acc c => if c.recursive then acc else c.members.foldl f acc) init

def EffectPlan.procedure? (plan : EffectPlan) (name : String) := plan.procedures.get[name]?

/-- Local and published accesses carry the same result and ordinary-exit contract. -/
def EffectPlan.exactAccess? (plan : EffectPlan) (name : String) : Option ExactAccess :=
  (plan.accesses.get[name]?).bind (·.get)

def EffectPlan.writtenActuals (plan : EffectPlan) (name : String) (args : List Nat) :=
  plan.inputs.writes name args

def EffectPlan.summary (plan : EffectPlan) (name : String) (arity := 0) : CallSummary :=
  (plan.summaries.get[name]?).elim (plan.ctx.lookup name arity) (·.get)

/-- A checked boundary separates input storage. Forward fields only
    while their root, descriptor and backing allocation remain stable. -/
def EffectPlan.stableFields? (plan : EffectPlan) (name : String) : Option (Nat → Bool) := do
  guard plan.ctx.admittedFields
  let effects := (plan.summary name).during
  guard (!(effects.external || effects.allocation || effects.release))
  let changes : BitMask := effects.writes ||| effects.descriptors
  return fun i => !changes.contains i

def EffectPlan.returned (plan : EffectPlan) (name : String) (ok : Bool) : ReturnBounds.Row :=
  plan.indices.get.lookup name ok

def EffectPlan.published (plan : EffectPlan) (name symbol : String) : CallSummary :=
  let indices := (plan.indices.get[name]?.bind (·.get)).map fun row => {row with worker := symbol}
  {plan.summary name with indices}

def EffectPlan.atProc (plan : EffectPlan) (p : CheckedProc) : EffectCursor :=
  ⟨{plan.ctx with lookup := fun n k => plan.summary n k}, plan.inputs, p.decl.slots.toArray, p.graph.calls⟩

def EffectCursor.onEdge (c : EffectCursor) (ins : Instr) (exit : SSA.Exit) : Footprint :=
  match ins with
  | .step op .. => c.onOp op exit
  | .fault => {release := true}
  | _ => {}

def EffectPlan.onEdge (plan : EffectPlan) (p : CheckedProc) (pc : Nat) (exit : SSA.Exit) : Footprint :=
  (p.code[pc]?).elim {} fun ins => (plan.atProc p).onEdge ins exit

/-- All observable effects, including those committed before a fault or
    divergence. A schedule which changes order must account for those too. -/
def EffectPlan.region (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) : Footprint :=
  let cursor := plan.atProc p
  pcs.foldl (init := ({} : Footprint)) fun row pc =>
    row.join (cursor.instruction p.code[pc]!).during

def EffectPlan.stableExtent (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) (slot : Nat) : Bool :=
  (plan.region p pcs).stableExtent slot

end Vive.Core
