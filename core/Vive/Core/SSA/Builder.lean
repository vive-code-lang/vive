-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.Membership
import Vive.Core.SSA.Signatures
import Vive.Core.SSA.Index
import Vive.Core.ValueInputs.Cleanup
import Vive.ControlFlow.Reachable
import Vive.Source.LayoutQuery

/-! Index the definitions and predecessor edges used to name frame values. -/
namespace Vive.Core.SSA.Builder

/-- A layout query can change value and a precision conversion can
    become a bitwise copy. A primitive key guard restores both inputs.
    Keep each result's original SSA identity. -/
def deferredRow (row : Line) : Bool :=
  match row.words with
  | "read.place" :: _ :: _ :: "stride" :: _ => true
  | op :: _ => op == "value.eq" || op == "fp.convert" || (Source.LayoutQuery.fromOp? op).isSome
  | _ => false

def deferredResult (d : Proc) (pc : Nat) := d.body[pc]?.any deferredRow

def literalValue (deferred : Nat → Bool) (pc dst : Nat) (n : UInt64) : Value :=
  if deferred pc then .result pc dst true else .literal n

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

@[inline] def SiteEffects.readArg (e : SiteEffects) : Arg → SiteEffects
  | .lit _ => e
  | .reg i => e.read i

def SiteEffects.window (e : SiteEffects) (w : CallWindow) := (e.readArg w.start).readArg w.count

/-- Name the value written on a primitive instruction’s success edge. -/
@[inline] def provide (deferred : Nat → Bool) (pc : Nat) (op : Op) (i : Nat) : Definition :=
  match op with
  | .set _ (.lit n) => .value (literalValue deferred pc i n)
  | .scalar _ (.boolSet b) => .value (.boolean b)
  | .set _ (.reg src) | .move src _ => .copy src
  | .scalar _ (.copy src) => if deferred pc then .value (.result pc i true) else .copy src
  | _ => .value (.result pc i true)

def footprint (deferred : Nat → Bool) (pc : Nat) (ins : Core.Instr)
    (returns : List Nat) (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : SiteEffects := Id.run do
  let .step op .. := ins | return {reads := returns}
  if let .bank .cleanup := op then
    return {success := cleanup.get.map fun i => (i,.value .vacant)}
  if let .call name _ args windows := op then
    let formals := calls.get! name
    let capacity := if SiteEffects.wide formals.size then formals.size else 0
    return Analysis.withMembers capacity (retained name) fun kept =>
      let actuals := Analysis.Indexed.foldl args (SiteEffects.start formals.size) fun e j i =>
        let f := formals[j]!
        e.argument pc i f (f.sharedReference || kept j)
      windows.foldl SiteEffects.window actuals
  -- Primitive operands never need a slot table.
  let read := fun (s : SiteEffects) i => inline ({s with slots := none}.read i)
  let write := fun (s : SiteEffects) i v => {s with success := (i,v)::s.success, slots := none}
  let restore := fun (s : SiteEffects) i => s.define i true (.value (.result pc i true)) (.value (.result pc i false))
  let slot := fun (s : SiteEffects) role i => match role with
    | .read => read s i
    | .address =>
      -- Structural calls restore their key arguments on both exits.
      -- The checked and specialized graphs need the same fresh names.
      match op with
      | .equal a b | .compareKeys _ a b | .hash a b =>
        if a == b then read s i
        else restore s i
      | _ => read s i
    | .write => write s i (provide deferred pc op i)
    | .update => write (read s i) i (provide deferred pc op i)
    | .take => write (read s i) i (.value .vacant)
    | .clear => write s i (.value .vacant)
    | .actual => unreachable!
  let word := fun (s : SiteEffects) a => match a with
    | .reg i =>
      -- A primitive word relation can specialize a structural comparison.
      match op with
      | .cmp .eq (.reg _) (.reg _) => if deferred pc then restore s i else read s i
      | .bin .order d (.reg x) (.reg y) =>
        if x != y && d != x && d != y then restore s i else read s i
      | _ => read s i
    | .lit _ => s
  return op.foldOperands {} slot word

/-- Entry slots whose names survive every indexed write. -/
def unchangedInputs (entry : Array Bool) (effects : Array SiteEffects) : Array Bool :=
  let clear := fun (flags : Array Bool) (ws : List (Nat × Definition)) =>
    ws.foldl (fun fixed item => fixed.set! item.1 false) flags
  effects.foldl (fun fixed e => clear (clear fixed e.success) e.refusal) entry

/-- Share an incoming edge only through a site with one predecessor and
    no writes on either exit. -/
@[inline] def priorEdge (preds : Array (List Edge)) (effects : Array SiteEffects)
    (incoming : Array Edge) (e : Edge) : Edge :=
  match e with
  | .from prev _ =>
    if prev < incoming.size && effects[prev]!.success.isEmpty && effects[prev]!.refusal.isEmpty &&
        (preds[prev]! matches [_]) then incoming[prev]! else e
  | .entry => .entry

@[inline] def queueEdge (preds : Array (List Edge)) (effects : Array SiteEffects)
    (q : Array Edge × List Nat) (pc : Nat) :=
  let (incoming,later) := q
  let edge := match preds[pc]! with | [e] => priorEdge preds effects incoming e | _ => .entry
  let later := match edge with
    | .from p _ => if p ≥ pc then pc :: later else later
    | .entry => later
  (incoming.push edge,later)

/-- Share each available predecessor and revisit unresolved links newest first. -/
def sharedEdges (n : Nat) (preds : Array (List Edge)) (effects : Array SiteEffects) : Array Edge :=
  let (incoming,later) := n.fold (fun pc _ q => queueEdge preds effects q pc) (Array.emptyWithCapacity n,[])
  later.foldl (fun es pc => es.set! pc (priorEdge preds effects es es[pc]!)) incoming

@[inline] def inlineBefore (code : Array Core.Instr) (preds : Array (List Edge)) (pc : Nat) : Option Nat := do
  let [.from prev .success] := preds[pc]! | none
  if prev+1 != pc then none else
    let .step op .. := code[prev]! | none
    if op.canTakeFailure then none else some prev

/-- Index each straight-line definition once, in source order for its slot. -/
def CFG.index (entry : Array Bool) (code : Array Core.Instr) (effects : Array SiteEffects)
    (preds : Array (List Edge)) : CFG :=
  let init : Array Nat × Array (Array (Nat × Definition)) := (Array.range code.size,Array.replicate entry.size #[])
  let (heads,writes) := (1,code.size).foldI (fun pc _ _ (heads,writes) =>
    match inlineBefore code preds pc with
    | none => (heads,writes)
    | some prev =>
      let next := effects[prev]!.success.foldl (fun s (i,d) => s.modify i (·.push (prev,d))) writes
      (heads.set! pc heads[prev]!,next)) init
  ⟨entry,unchangedInputs entry effects,effects,preds,sharedEdges code.size preds effects,heads,writes⟩

def cleanup (d : Proc) := Thunk.mk fun _ => ValueInputs.cleanup d

def active (code : Array Core.Instr) :=
  (Vive.ControlFlow.reachable code.size fun pc =>
    (Core.Instr.successors code[pc]!).filter (· < code.size)).toOption.get!

def recordEdges (pc : Nat) (preds : Array (List Edge)) (outs : List (Nat × Exit)) :=
  outs.foldl (fun preds (dst,exit) => preds.modify dst (.from pc exit :: ·)) preds

@[inline] def collect (deferred : Nat → Bool) (code : Array Core.Instr) (live : Array Bool) (returns : Core.Instr → List Nat)
    (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : Array SiteEffects × Array (List Edge) :=
  let init : Array SiteEffects × Array (List Edge) := (Array.emptyWithCapacity code.size,Array.replicate code.size [])
  let (effects,preds) := code.size.fold (fun pc bound (effects,preds) =>
    if !(live[pc]?.getD false) then (effects.push {},preds) else
    let ins := code[pc]
    let effects := effects.push (footprint deferred pc ins (returns ins) cleanup calls retained)
    let preds := recordEdges pc preds (successors ins)
    (effects,preds)) init
  (effects,preds.modify 0 (.entry :: ·))

@[inline] def configure (deferred : Nat → Bool) (slots : Array Slot) (code : Array Core.Instr) (live : Array Bool) (returns : Core.Instr → List Nat)
    (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) :=
  let inventory := collect deferred code live returns cleanup calls retained
  CFG.index (slots.map (·.live)) code inventory.1 inventory.2

def configuration (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :=
  let exits := ExitSlots.ofDecl d
  configure (deferredResult d) d.slots.toArray code (active code) exits.read (cleanup d) calls retained

end Vive.Core.SSA.Builder
