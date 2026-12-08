-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.IR
import Vive.Core.SSA.Search
import Vive.Core.ValueInputs
import Vive.ControlFlow

/-! Index the definitions and predecessor edges used to name frame values. -/
namespace Vive.Core.SSA.Builder

inductive Definition where
  | value (v : Value)
  | copy (source : Nat)
  deriving Inhabited

structure SiteEffects where
  reads : List Nat := []
  success : List (Nat × Definition) := []
  refusal : List (Nat × Definition) := []
  deriving Inhabited

def SiteEffects.read (s : SiteEffects) (i : Nat) :=
  {s with reads := s.reads.insert i}

def SiteEffects.write (s : SiteEffects) (ok : Bool) (i : Nat) (v : Definition) :=
  if ok then {s with success := (i,v) :: s.success} else {s with refusal := (i,v) :: s.refusal}

def SiteEffects.definition (s : SiteEffects) (exit : Exit) (i : Nat) :=
  match exit with
  | .success => s.success.lookup i
  | .refusal => s.refusal.lookup i
  | .preflight => none

/-- Size, alignment and view stride can change when a generic body is
    specialized. Only an explicit word assignment promises a stable literal. -/
def deferredLiteral (d : Proc) (pc : Nat) : Bool :=
  !d.params.isEmpty && d.body[pc]?.any (fun row => row.words.head? != some "set")

def literalValue (deferred : Nat → Bool) (pc dst : Nat) (n : UInt64) : Value :=
  if deferred pc then .result pc dst true else .literal n

def footprint (deferred : Nat → Bool) (pc : Nat) (ins : Core.Instr)
    (returns : List Nat) (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : SiteEffects := Id.run do
  let .step op .. := ins | return {reads := returns}
  if let .bank .cleanup := op then
    return {success := cleanup.get.map fun i => (i,.value .vacant)}
  if let .call name _ args windows := op then
    let formals := calls.get! name
    let kept := retained name
    let mut effects : SiteEffects := {}
    for (i,j) in args.zipIdx do
      let f := formals[j]!
      if f.input then effects := effects.read i
      unless f.sharedReference || kept.contains j do
        for ok in [true,false] do
          let live := f.occupied (if ok then .success else .refusal)
          effects := effects.write ok i (.value (if live then .result pc i ok else .vacant))
    for win in windows do
      for a in [win.start,win.count] do
        if let .reg i := a then effects := effects.read i
    return effects
  let value := fun i => match op with
    | .set _ (.lit n) => Definition.value (literalValue deferred pc i n)
    | .scalar _ (.boolSet b) => Definition.value (.boolean b)
    | .set _ (.reg src) | .move src _ | .scalar _ (.copy src) => .copy src
    | _ => .value (.result pc i true)
  let slot := fun (s : SiteEffects) role i => match role with
    | .read | .address => s.read i
    | .write => s.write true i (value i)
    | .update => (s.read i).write true i (value i)
    | .take => (s.read i).write true i (.value .vacant)
    | .clear => s.write true i (.value .vacant)
    | .actual => unreachable!
  let word := fun (s : SiteEffects) a => match a with
    | .reg i => s.read i
    | .lit _ => s
  return op.foldOperands {} slot word

structure CFG where
  entry : Array Bool
  fixedInputs : Array Bool
  effects : Array SiteEffects
  predecessors : Array (List Edge)
  sharedIncoming : Array Edge
  heads : Array Nat
  writes : Array (Array (Nat × Definition))

/-- Entry slots whose names survive every indexed write. -/
def unchangedInputs (entry : Array Bool) (effects : Array SiteEffects) : Array Bool := Id.run do
  let mut fixed := entry
  for e in effects do
    for (i,_) in e.success do fixed := fixed.set! i false
    for (i,_) in e.refusal do fixed := fixed.set! i false
  return fixed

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
  -- Collapse maximal single-predecessor paths that contain no write on
  -- either edge. A writable site stops the shortcut for every home.
  let mut incoming := Array.replicate code.size Edge.entry
  for pc in [:code.size] do
    let [edge] := preds[pc]! | continue
    let earlier := match edge with
      | .from prev _ =>
        if prev < pc && effects[prev]!.success.isEmpty && effects[prev]!.refusal.isEmpty &&
            (preds[prev]! matches [_]) then incoming[prev]! else edge
      | .entry => edge
    incoming := incoming.set! pc earlier
  return ⟨entry,fixed,effects,preds,incoming,heads,writes⟩

/-- Find the last write before a use, within its own basic block. -/
def CFG.localWrite? (cfg : CFG) (head pc slot : Nat) : Option (Nat × Definition) :=
  latest? cfg.writes[slot]! head pc

def returned (d : Proc) : Core.Instr → List Nat :=
  let formals := d.args.zipIdx
  let onExit := fun ok => Thunk.mk fun _ =>
    let names := d.exitNames ok
    formals.filterMap fun (s,i) => if names.contains s.name then some i else none
  let onSuccess := onExit true
  let onRefusal := onExit false
  fun
    | .ret true => onSuccess.get | .ret false => onRefusal.get | _ => []

def cleanup (d : Proc) :=
  let slots := d.slots.toArray
  Thunk.mk fun _ => slots.toList.zipIdx.filterMap fun (s,i) =>
    if (s.ty == .word || s.ty == .owner) && !ValueInputs.retained d i then some i else none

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
