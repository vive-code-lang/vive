-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SlotTable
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
  /-- A callable host entry supplies no service grants. -/
  hostEntry : Bool := false
  admittedFields : Bool := false
  lookup : String → Nat → CallSummary := fun _ => CallSummary.unknown
  isCallback : Array Slot → HostView.Op → Bool → Bool := fun _ _ _ => true
  /-- Extent of a provider's precomputed rows in this compilation unit. -/
  imageCount? : String → Option Nat := fun _ => none

private def primitive (ctx : EffectContext) (slots : Array Slot) (op : Op) (ok : Bool) : Footprint :=
  let e : Footprint := match op with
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
  op.foldOperands e (fun state role i => Id.run do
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
        f := {f with descriptors := f.descriptors ||| m, ownership := f.ownership || t.owns}
    return f) fun state _ => state

/-- Coordinates of an effect at a checked instruction. The table of slots
    and the call contracts belong to the caller, including for imported code. -/
structure EffectCursor where
  private ctx : EffectContext
  private inputs : InputPlan
  private slots : Array Slot
  private calls : SSA.Signatures

/-- Retained inputs and borrowed windows keep the caller's descriptor.
    Payload effects can still propagate through the corresponding slot. -/
@[inline] def InputPlan.withFixedDescriptors (inputs : InputPlan) (name : String) (arity : Nat)
    (windows : List CallWindow) (read : (Nat → Bool) → α) :=
  let kept := windows.foldl (fun rest w => w.position :: rest) (inputs.getD name [])
  Analysis.withMembers arity kept read

/-- Resolve the worker and its argument mapping once for all exit and
    prefix queries at this instruction. -/
private structure CallSite where
  callee : CallSummary
  slots : Array Slot
  formals : Array SSA.Formal
  actuals : List Nat
  fixed : Nat → Bool
  preflight : Bool

private def EffectCursor.callSite (c : EffectCursor) (name : String) (args : List Nat)
    (ws : List CallWindow) : CallSite :=
  let arity := args.length
  c.inputs.withFixedDescriptors name arity ws fun fixed =>
    ⟨c.ctx.lookup name arity,c.slots,c.calls.get! name,args,fixed,!ws.isEmpty⟩

/-- Map formals to the storage at this call. Changing the occupancy of a
    place changes its descriptor even without a payload write. A window
    formal cannot replace its caller's descriptor. -/
private def CallSite.project (c : CallSite) (exit : Option SSA.Exit) (e : Footprint) : Footprint :=
  Analysis.Indexed.foldl c.actuals {e with reads := 0,writes := 0,descriptors := 0} fun r j a =>
    let m := BitMask.bit a
    let r := if e.reads.contains j then {r with reads := r.reads ||| m} else r
    let r := if e.writes.contains j then {r with writes := r.writes ||| m} else r
    let changes := e.descriptors.contains j || (!c.slots[a]!.ty.isScalar &&
      exit.any fun side => c.formals[j]!.input != c.formals[j]!.occupied side)
    if changes && !c.fixed j then
      {r with descriptors := r.descriptors ||| m}
    else r

private def CallSite.onReturn? (c : CallSite) (ok : Bool) : Option Footprint :=
  (if ok then c.callee.success else c.callee.refusal).map
    (c.project (some (if ok then .success else .refusal)))

def EffectCursor.onOp (c : EffectCursor) (op : Op) (exit : SSA.Exit) : Footprint :=
  match exit, op with
  | .preflight, _ => {}
  | _, .call name _ args ws =>
    ((c.callSite name args ws).onReturn? (exit == .success)).getD {}
  | .refusal, _ => if op.canTakeFailure then primitive c.ctx c.slots op false else {}
  | .success, _ => primitive c.ctx c.slots op true

/-- The prefix may include effects on a call path that never returns. The
    successors describe only effects committed on each particular return. -/
structure EffectTransfer where
  next : List (Nat × Footprint) := []
  during : Footprint := {}
  /-- Caller slots read at a dynamic index in inline array storage. -/
  indexedReads : BitMask := 0
  mayFault : Bool := false
  mayDiverge : Bool := false
  deriving Inhabited

@[inline] private def EffectTransfer.add (t : EffectTransfer) (dst : Nat) (e : Footprint) :=
  {t with next := (dst,e) :: t.next, during := t.during.join e}

private def CallSite.transfer (c : CallSite) (yes no : Nat) : EffectTransfer := Id.run do
  let indexedReads := c.callee.indexedReads?.elim 0 fun mask =>
    Analysis.Indexed.foldl c.actuals 0 fun bits i arg => if mask.contains i then bits ||| BitMask.bit arg else bits
  let mut t : EffectTransfer := {
    during := c.project none c.callee.during, indexedReads,
    mayFault := c.callee.mayFault, mayDiverge := c.callee.mayDiverge}
  if let some e := c.onReturn? true then t := t.add yes e
  if let some e := c.onReturn? false then t := t.add no e
  if c.preflight then t := {t with next := (no,{}) :: t.next}
  return t

private def EffectCursor.primitiveTransfer (c : EffectCursor) (op : Op) (yes no : Nat) : EffectTransfer :=
  let e := primitive c.ctx c.slots op true
  let indexedReads := match op with
    | .borrowCell _ src (.reg _) | .object (.read _ src (.reg _) _) | .load _ src (.reg _) =>
      if c.slots[src]!.ty.referent matches .array .. then BitMask.bit src else 0
    | _ => 0
  let t : EffectTransfer := {next := [(yes,e)], during := e, indexedReads}
  let t := if op.canTakeFailure then t.add no (primitive c.ctx c.slots op false) else t
  {t with mayFault := t.during.external, mayDiverge := t.during.external}

def EffectCursor.instruction (c : EffectCursor) : Instr → EffectTransfer
  | .jump dst => {next := [(dst,{})]}
  | .ret _ => {}
  | .fault => {mayFault := true, during := {release := true}}
  | .step (.call name _ args ws) yes no => (c.callSite name args ws).transfer yes no
  | .step op yes no => c.primitiveTransfer op yes no

namespace EffectPlan

structure Component where
  members : List CheckedProc
  recursive : Bool

structure Worker where
  access : Option ExactAccess
  summary : Thunk CallSummary

abbrev Workers := CallIndex Worker

def Workers.access? (rows : Workers) (name : String) := rows[name]?.bind (·.get.access)

def Workers.lookup (rows : Workers) (ctx : EffectContext) (name : String) (arity : Nat) :=
  rows[name]?.elim (ctx.lookup name arity) (·.get.summary.get)

end EffectPlan

structure EffectPlan where
  private order : Thunk (List EffectPlan.Component)
  /-- Effects and worker planning share the first procedure for each name. -/
  procedures : Thunk (Std.HashMap String CheckedProc)
  private workers : Thunk EffectPlan.Workers
  private indices : Thunk ReturnBounds.Index
  private inputs : InputPlan
  private ctx : EffectContext
  private observers : Thunk (Result (Std.HashSet String))

def EffectPlan.protocolUsers (plan : EffectPlan) := plan.observers.get

def EffectPlan.imageCount? (plan : EffectPlan) := plan.ctx.imageCount?

/-- Visit nonrecursive workers in the same callee-first order as their summaries. -/
def EffectPlan.foldAcyclic (plan : EffectPlan) (f : α → CheckedProc → α) (init : α) : α :=
  plan.order.get.foldl (fun acc c => if c.recursive then acc else c.members.foldl f acc) init

def EffectPlan.procedure? (plan : EffectPlan) (name : String) := plan.procedures.get[name]?

/-- Local and published accesses carry the same result and ordinary-exit contract. -/
def EffectPlan.exactAccess? (plan : EffectPlan) (name : String) : Option ExactAccess :=
  plan.workers.get.access? name

def EffectPlan.retains (plan : EffectPlan) (name : String) (formal : Nat) :=
  (plan.inputs.getD name []).contains formal

def EffectPlan.writtenActuals (plan : EffectPlan) (name : String) (args : List Nat) :=
  plan.inputs.writes name args

def EffectPlan.summary (plan : EffectPlan) (name : String) (arity := 0) : CallSummary :=
  plan.workers.get.lookup plan.ctx name arity

-- Pass the thunk to the predicate. Otherwise arity expansion can
-- repeat the summary lookup at every projection.
private def unchangedField (changes : Thunk (Option BitMask)) (i : Nat) :=
  changes.get.any (!·.contains i)

/-- A checked boundary can query field stability. Resolve the worker's
    effects on the first query. Allocation, release and external
    effects rule out reuse for every root. -/
def EffectPlan.stableFields? (plan : EffectPlan) (name : String) : Option (Nat → Bool) := do
  guard plan.ctx.admittedFields
  let changes : Thunk (Option BitMask) := Thunk.mk fun _ => do
    let effects := (plan.summary name).during
    guard (!(effects.external || effects.allocation || effects.release))
    return effects.writes ||| effects.descriptors
  return unchangedField changes

def EffectPlan.returned (plan : EffectPlan) (name : String) (ok : Bool) : ReturnBounds.Row :=
  plan.indices.get.lookup name ok

def EffectPlan.published (plan : EffectPlan) (name symbol : String) : CallSummary :=
  let indices := (plan.indices.get[name]?.bind (·.get)).map fun row => {row with worker := symbol}
  {plan.summary name with indices}

def EffectPlan.atProc (plan : EffectPlan) (p : CheckedProc) (slots : SlotTable p := p.slotTable) : EffectCursor :=
  ⟨{plan.ctx with lookup := fun n k => plan.summary n k}, plan.inputs, slots.val, p.graph.calls⟩

def EffectCursor.onEdge (c : EffectCursor) (ins : Instr) (exit : SSA.Exit) : Footprint :=
  match ins with
  | .step op .. => c.onOp op exit
  | .fault => {release := true}
  | _ => {}

def EffectPlan.onEdge (plan : EffectPlan) (p : CheckedProc) (pc : Nat) (exit : SSA.Exit) : Footprint :=
  (p.code[pc]?).elim {} fun ins => (plan.atProc p).onEdge ins exit

/-- All observable effects, including those committed before a fault or
    divergence. A schedule which changes order must account for those too. -/
def EffectPlan.region (plan : EffectPlan) (slots : SlotTable p) (pcs : Array Nat) : Footprint :=
  let cursor := plan.atProc p slots
  pcs.foldl (init := ({} : Footprint)) fun row pc =>
    let during := (cursor.instruction p.code[pc]!).during
    if during == {} then row else row.join during

def EffectPlan.stableExtent (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) (slot : Nat) : Bool :=
  (plan.region p.slotTable pcs).stableExtent slot

end Vive.Core
