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

structure SlotEffect where
  read : Bool := false
  yes : Option Definition := none
  no : Option Definition := none

private abbrev Changes := List (Nat × Definition)

private abbrev effectsOf (reads : List Nat) (yes no : Changes) (i : Nat) : SlotEffect :=
  ⟨reads.contains i, yes.lookup i, no.lookup i⟩

private abbrev Slots (reads : List Nat) (yes no : Changes) :=
  {table : Std.HashMap Nat SlotEffect // ∀ i, table.getD i {} = effectsOf reads yes no i}

private theorem contains_insert (reads : List Nat) (i j : Nat) :
    (reads.insert i).contains j = (i == j || reads.contains j) := by
  exact Bool.eq_iff_iff.mpr (by simp [List.mem_insert_iff,eq_comm (a:=j) (b:=i)])

private def Slots.read (s : Slots reads yes no) (i : Nat) : Slots (reads.insert i) yes no :=
  ⟨s.val.insert i {s.val.getD i {} with read := true}, by
    intro j
    simp only [Std.HashMap.getD_insert,s.property,effectsOf,contains_insert]
    by_cases h : i = j
    · subst j; simp
    · simp [h]⟩

private def Slots.write (s : Slots reads yes no) (ok : Bool) (i : Nat) (v : Definition) :
    Slots reads (if ok then (i,v)::yes else yes) (if ok then no else (i,v)::no) :=
  let entry := s.val.getD i {}
  ⟨s.val.insert i (if ok then {entry with yes := some v} else {entry with no := some v}), by
    intro j
    simp only [Std.HashMap.getD_insert,entry,s.property,effectsOf]
    by_cases h : i = j
    · subst j; cases ok <;> simp
    · have h' : (j == i) = false := by simp [Ne.symm h]
      cases ok <;> simp [h,h',List.lookup_cons]⟩

structure SiteEffects where
  reads : List Nat := []
  success : List (Nat × Definition) := []
  refusal : List (Nat × Definition) := []
  private slots : Option (Slots reads success refusal) := none
  deriving Inhabited

private def wide (arity : Nat) : Bool := arity ≥ 64

/-- Wide calls query the same slots for read insertion, reaching definitions
    and operand binding. Short instructions keep their ordered lists alone. -/
def SiteEffects.start (width : Nat) : SiteEffects :=
  { slots := if wide width then some ⟨.emptyWithCapacity width, by simp [effectsOf]⟩ else none }

abbrev SiteEffects.withSlot (s : SiteEffects) (i : Nat) (f : SlotEffect → α) := f (effectsOf s.reads s.success s.refusal i)

@[inline] private def indexedSlot (s : SiteEffects) (i : Nat) (f : SlotEffect → α) :=
  match s.slots with
  | none => s.withSlot i f
  | some t => f (t.val.getD i {})

@[csimp] private theorem slot_eq : @SiteEffects.withSlot = @indexedSlot := by
  funext α s i f
  unfold indexedSlot
  cases s.slots with
  | none => rfl
  | some t => exact congrArg f (t.property i).symm

def SiteEffects.read (s : SiteEffects) (i : Nat) :=
  {s with reads := if s.withSlot i (·.read) then s.reads else i :: s.reads, slots := s.slots.map (Slots.read · i)}

def SiteEffects.write (s : SiteEffects) (ok : Bool) (i : Nat) (v : Definition) :=
  if ok then {s with success := (i,v) :: s.success, slots := s.slots.map (Slots.write · true i v)}
  else {s with refusal := (i,v) :: s.refusal, slots := s.slots.map (Slots.write · false i v)}

def SiteEffects.definition (s : SiteEffects) (exit : Exit) (i : Nat) :=
  match exit with
  | .success => s.withSlot i (·.yes)
  | .refusal => s.withSlot i (·.no)
  | .preflight => none

/-- Size, alignment and view stride can change when a generic body is
    specialized. Only an explicit word assignment promises a stable literal. -/
def deferredLiteral (d : Proc) (pc : Nat) : Bool :=
  !d.params.isEmpty && d.body[pc]?.any (fun row => row.words.head? != some "set")

def literalValue (deferred : Nat → Bool) (pc dst : Nat) (n : UInt64) : Value :=
  if deferred pc then .result pc dst true else .literal n

private structure Retained where
  contains : Nat → Bool

private abbrev retain (_width : Nat) (positions : List Nat) : Retained := ⟨positions.contains⟩

private def retainedSet (width : Nat) (positions : List Nat) : Retained :=
  if wide width && !positions.tail.isEmpty then
    let set := Std.HashSet.ofList positions
    ⟨set.contains⟩
  else retain width positions

@[csimp] private theorem retain_eq : retain = retainedSet := by
  funext width positions
  unfold retainedSet
  split
  · exact congrArg Retained.mk (funext fun _ => Std.HashSet.contains_ofList.symm)
  · rfl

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
  -- Primitive operands write only the success edge and never need a table.
  let read := fun (s : SiteEffects) i => inline ({s with slots := none}.read i)
  let write := fun (s : SiteEffects) i v => inline ({s with slots := none}.write true i v)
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
