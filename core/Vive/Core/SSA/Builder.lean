-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.SSA.Index
import Vive.Core.ValueInputs
import Vive.ControlFlow.Reachable
import Vive.Source.LayoutQuery

/-! Index the definitions and predecessor edges used to name frame values. -/
namespace Vive.Core.SSA.Builder

/-- Layout results can change during specialization. Keep each query's
    identity, even when concrete queries yield the same word. -/
def deferredLiteral (d : Proc) (pc : Nat) : Bool :=
  d.body[pc]?.any fun row =>
    match row.words with
    | "read.place" :: _ :: _ :: "stride" :: _ => true
    | op :: _ => (Source.LayoutQuery.fromOp? op).isSome
    | _ => false

def literalValue (deferred : Nat → Bool) (pc dst : Nat) (n : UInt64) : Value :=
  if deferred pc then .result pc dst true else .literal n

private structure Retained where
  contains : Nat → Bool

private abbrev retain (_width : Nat) (positions : List Nat) : Retained := ⟨positions.contains⟩

private def retainedSet (width : Nat) (positions : List Nat) : Retained :=
  if SiteEffects.wide width && !positions.tail.isEmpty then
    let set := Std.HashSet.ofList positions
    ⟨set.contains⟩
  else retain width positions

@[csimp] private theorem retain_eq : retain = retainedSet := by
  funext width positions
  unfold retainedSet
  split
  · exact congrArg Retained.mk (funext fun _ => Std.HashSet.contains_ofList.symm)
  · rfl

/-- Shared references and retained inputs keep their names. Other actuals
    publish a result or become vacant on each exit. -/
def SiteEffects.argument (effects : SiteEffects) (pc i : Nat) (f : Formal) (preserved : Bool) :=
  if preserved then
    if f.input then effects.read i else effects
  else
    let result := fun (ok : Bool) =>
      let live := f.occupied (if ok then .success else .refusal)
      Definition.value (if live then .result pc i ok else .vacant)
    effects.define i f.input (result true) (result false)

def footprint (deferred : Nat → Bool) (pc : Nat) (ins : Core.Instr)
    (returns : List Nat) (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : SiteEffects := Id.run do
  let .step op .. := ins | return {reads := returns}
  if let .bank .cleanup := op then
    return {success := cleanup.get.map fun i => (i,.value .vacant)}
  if let .call name _ args windows := op then
    let formals := calls.get! name
    let kept := retain formals.size (retained name)
    let mut effects := SiteEffects.start formals.size
    for (i,j) in args.zipIdx do
      let f := formals[j]!
      effects := effects.argument pc i f (f.sharedReference || kept.contains j)
    for win in windows do
      for a in [win.start,win.count] do
        if let .reg i := a then effects := effects.read i
    return effects
  let value := fun i => match op with
    | .set _ (.lit n) => Definition.value (literalValue deferred pc i n)
    | .scalar _ (.boolSet b) => Definition.value (.boolean b)
    | .set _ (.reg src) | .move src _ | .scalar _ (.copy src) => .copy src
    | _ => .value (.result pc i true)
  -- Primitive operands write only the success edge and never need a table.
  let read := fun (s : SiteEffects) i => inline ({s with slots := none}.read i)
  let write := fun (s : SiteEffects) i v => {s with success := (i,v)::s.success, slots := none}
  let slot := fun (s : SiteEffects) role i => match role with
    | .read | .address => read s i
    | .write => write s i (value i)
    | .update => write (read s i) i (value i)
    | .take => write (read s i) i (.value .vacant)
    | .clear => write s i (.value .vacant)
    | .actual => unreachable!
  let word := fun (s : SiteEffects) a => match a with
    | .reg i => read s i
    | .lit _ => s
  return op.foldOperands {} slot word

/-- Entry slots whose names survive every indexed write. -/
def unchangedInputs (entry : Array Bool) (effects : Array SiteEffects) : Array Bool := Id.run do
  let mut fixed := entry
  for e in effects do
    for (i,_) in e.success do fixed := fixed.set! i false
    for (i,_) in e.refusal do fixed := fixed.set! i false
  return fixed

/-- Share an incoming edge only through a site with one predecessor and
    no writes on either exit. -/
@[inline] def priorEdge (preds : Array (List Edge)) (effects : Array SiteEffects)
    (incoming : Array Edge) (e : Edge) : Edge :=
  match e with
  | .from prev _ =>
    if prev < incoming.size && effects[prev]!.success.isEmpty && effects[prev]!.refusal.isEmpty &&
        (preds[prev]! matches [_]) then incoming[prev]! else e
  | .entry => .entry

/-- Each new site shares its already available predecessor. Revisit only
    unresolved links, newest first, once their predecessors are available. -/
def sharedEdges (n : Nat) (preds : Array (List Edge)) (effects : Array SiteEffects) : Array Edge := Id.run do
  let mut incoming := Array.emptyWithCapacity n
  let mut later := []
  for pc in [:n] do
    let edge := match preds[pc]! with | [e] => priorEdge preds effects incoming e | _ => .entry
    later := match edge with
      | .from p _ => if p ≥ pc then pc :: later else later
      | .entry => later
    incoming := incoming.push edge
  return later.foldl (fun (es : Array Edge) pc => es.set! pc (priorEdge preds effects es es[pc]!)) incoming

/-- Index each straight-line definition once, in source order for its slot. -/
def CFG.index (entry : Array Bool) (code : Array Core.Instr) (effects : Array SiteEffects)
    (preds : Array (List Edge)) : CFG := Id.run do
  let mut heads := Array.range code.size
  let mut writes := Array.replicate entry.size #[]
  for pc in [1:code.size] do
    let [.from prev .success] := preds[pc]! | continue
    unless prev+1 == pc do continue
    let .step op .. := code[prev]! | continue
    if op.canTakeFailure then continue
    let head := heads[prev]!
    heads := heads.set! pc head
    for (slot,defn) in effects[prev]!.success do
      writes := writes.modify slot (·.push (prev,defn))
  let fixed := unchangedInputs entry effects
  let incoming := sharedEdges code.size preds effects
  return ⟨entry,fixed,effects,preds,incoming,heads,writes⟩

def returned (d : Proc) : Core.Instr → List Nat :=
  let formals := d.args.zipIdx
  let onExit := fun ok => Thunk.mk fun _ =>
    let names := d.exitNames ok
    formals.filterMap fun (s,i) => if names.contains s.name then some i else none
  let onSuccess := onExit true
  let onRefusal := onExit false
  fun
    | .ret true => onSuccess.get | .ret false => onRefusal.get | _ => []

def cleanup (d : Proc) := Thunk.mk fun _ => ValueInputs.cleanup d

def active (code : Array Core.Instr) :=
  (Vive.ControlFlow.reachable code.size fun pc =>
    (Core.Instr.successors code[pc]!).filter (· < code.size)).toOption.get!

@[inline] def collect (deferred : Nat → Bool) (code : Array Core.Instr) (live : Array Bool) (returns : Core.Instr → List Nat)
    (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : Array SiteEffects × Array (List Edge) := Id.run do
  let mut effects := #[]
  let mut preds : Array (List Edge) := Array.replicate code.size []
  for h : pc in [:code.size] do
    let ins := code[pc]
    if !(live[pc]?.getD false) then
      effects := effects.push {}
      continue
    effects := effects.push (footprint deferred pc ins (returns ins) cleanup calls retained)
    for (dst,exit) in successors ins do preds := preds.modify dst (.from pc exit :: ·)
  return (effects,preds.modify 0 (.entry :: ·))

@[inline] def configure (deferred : Nat → Bool) (slots : Array Slot) (code : Array Core.Instr) (live : Array Bool) (returns : Core.Instr → List Nat)
    (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) :=
  let inventory := collect deferred code live returns cleanup calls retained
  CFG.index (slots.map (·.live)) code inventory.1 inventory.2

def configuration (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :=
  configure (deferredLiteral d) d.slots.toArray code (active code) (returned d) (cleanup d) calls retained

end Vive.Core.SSA.Builder
