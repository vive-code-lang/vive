-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Certification
import Vive.Model.Encoding
import Vive.Elaborate
import Vive.Core.IR.CaseFields
import Vive.Core.Check.Capabilities
import Vive.Core.Check.Refusals

namespace Vive.Frame.WordGraph

abbrev Instruction := Language.Instr Standard.Op Standard.Cut

/-- The model uses dense labels. `origins` maps each label back to the
    instruction in the checked Core procedure. -/
structure View where
  source : Elaborate.SourceProc Standard.Ctx Standard.Op Standard.Cut
  origins : Array Nat

private def compact (entry : Standard.Ctx) (exits : Standard.Ctx × Standard.Ctx)
    (code : Array (Option Instruction)) (locals : List Nat) : View := Id.run do
  let mut blocks := #[]
  let mut origins := #[]
  for h : pc in [:code.size] do
    if let some instr := code[pc] then
      blocks := blocks.push instr
      origins := origins.push pc
  if blocks.size != code.size then
    let mut targets := Array.replicate code.size 0
    for h : i in [:origins.size] do
      targets := targets.set! origins[i] i
    blocks := blocks.map fun instr => instr.retarget (targets[·]!)
  if !locals.isEmpty then
    for i in [:blocks.size] do
      if let some (.ret ok) := blocks[i]? then
        let label := blocks.size
        blocks := (blocks.set! i (.step (.inl (.system (.variant (.clear locals)))) label label)).push (.ret ok)
        origins := origins.push origins[i]!
  return ⟨⟨entry, exits, blocks.toList⟩, origins⟩

open Core

private def variantKind (rs : List Core.Record) (t : Core.Ty) : Option (List Nat) := do
  let .named name args := t | none
  let r ← rs.find? (·.name == name)
  guard (!r.isHostOwned && !r.cases.isEmpty)
  let rows := r.payloadTypes args
  guard (rows.all fun row => row.all fun ty => ty == .word || ty == .boolean || ty.intDomain?.any (· != .octet))
  return rows.map List.length

def variantOp? (q : Core.Proc) (rs : List Core.Record) : Core.Op → Option System.VariantOp
  | .inject dst k ids => do
    let arms ← row dst
    guard (k.toUInt64.toNat == k)
    return .inject dst arms k.toUInt64 ids
  | .caseOf src k ids false => (row src).map fun _ => .openArm src k ids
  | .scalar dst (.copy i) => (row i).map fun _ => .copy i dst
  | _ => none
where row i := q.slots[i]?.bind fun s => variantKind rs s.ty

/-- Resolve slot kinds once. Equal return masks can still carry different protocol grants. -/
private def boundaries (p : Proc) (rs : List Record) (scratch : Nat) : Result (Standard.Ctx × Standard.Ctx × Standard.Ctx) := do
  let slots ← p.args.mapM fun s => do
    let kind ← match s.ty with
      | .word | .boolean => pure System.Kind.word
      | .owner => pure System.Kind.owner
      | ty =>
        if ty.intDomain?.any (· != .octet) then pure System.Kind.word
        else if let some arms := variantKind rs ty then pure (.variant arms)
        else throw s!"slot '{s.name}' has type {s.ty.spelling}, outside the scheduler's word, variant and owner rows"
    return (s,kind)
  let row := fun (live : Slot → Bool) =>
    (slots.map fun (s,kind) => if live s then kind else .vacant) ++ List.replicate scratch .vacant
  let exit := fun names =>
    Analysis.withMembers slots.length names fun live => row (fun s => live s.name)
  let yes := exit p.yes
  let no := if p.yes == p.no then yes else exit p.no
  let c := p.capabilities
  return (c.entry.model (row (·.live)), c.yes.model yes, c.no.model no)

/-- Instructions that operate directly on a bank have the same operands in the model. -/
private def operation (p : Proc) : Op → Option Standard.Op
  | .protocol op => some op.model
  | .bank op => some (.inl (.system op.model))
  | .clear i => system (.clear i)
  | .set dst a => system (.set dst a)
  | .scalar dst (.integer op (.lit x) (.lit y)) => do
    system (.set dst (.lit (← op.eval x y)))
  | .scalar dst (.integer op src (.lit _)) => do
    -- At width 64 both canonicalizations preserve every bit, including the sign.
    guard ((op.fn matches .set | .bits) && op.src.width == .u64 && op.dst.rep.width == .u64)
    system (.set dst src)
  | .scalar dst (.boolSet b) => system (.set dst (.lit (if b then 1 else 0)))
  | .scalar dst (.copy src) | .scalar dst (.wordOfBool src) => system (.set dst (.reg src))
  | .countZeros .low dst a => system (.ctz dst a)
  | .bin f dst a b => system (.bin f dst a b)
  | .cmp f a b => system (.test f a b)
  | .move src dst => system (.move src dst)
  | .drop i => system (if p.slots[i]!.ty == .owner then .release i else .clear i)
  | .alloc dst n => system (.allocate dst n)
  | .reserve i n => system (.grow i n)
  | .load dst i n => system (.load dst i n)
  | .store i n a => system (.store i n a)
  | _ => none
where system (op : System.Op) := some (.inl (.system op))

/-- A pure write outside the visible bank falls through. Check both
    edges of a comparison involving a local word. -/
def localWord? (visible : Nat → Bool) (op : Op) (a b : Nat) : Option Instruction :=
  match op with
  | .set dst _ | .bin _ dst _ _ => if visible dst then none else some (.jump a)
  | .cmp .. => some (.branch a b)
  | _ => none

private def instruction (rs : List Record) (scratch : Nat) (p : CheckedProc)
    (visible : Option (Nat → Bool)) (lookup : String → Result (Nat × CheckedProc)) (pc : Nat) : Result Instruction := do
  -- Only pure word decisions may touch an omitted local.
  if let some bank := visible then
    if let .step op a b := p.code[pc]! then
      let localAt := fun (i : Nat) => if bank i then none else some i
      let used := op.foldOperands none (fun found _ i => found <|> localAt i)
        (fun found arg => match arg with | .lit _ => found | .reg i => found <|> localAt i)
      if let some i := used then
        if let some step := localWord? bank op a b then return step
        throw s!"instruction uses local slot '{p.decl.slots[i]!.name}'"
  match p.code[pc]! with
  | .ret ok => pure (.ret ok)
  | .jump dst => pure (.jump dst)
  | .step .choice a b => pure (.branch a b)
  | .step (.call name _ slots []) a b => do
    let (id,callee) ← lookup name
    unless slots == List.range slots.length do throw "call operands must be a contiguous prefix in frame order"
    if slots.length == p.decl.args.length then
      if p.decl.body[pc]!.tailCall then return .tail id
      -- A fixed call can send both exits to the same return. When
      -- their live slots differ, only the tail transfer fits.
      if a == b && (p.code[a]! matches .ret true) then
        let d := callee.decl
        let split := d.yes.length != d.no.length || !(Analysis.withMembers d.yes.length d.no d.yes.all)
        if split && d.fixedExit callee.code then return .tail id
    let cut := Capabilities.callCut p pc callee.decl
    if scratch != 0 && slots.length != p.decl.args.length then
      throw "call operands must include the whole frame before the scratch rows"
    return .call ((slots.length + scratch,cut.1.2),cut.2) id a b
  | .step .joinStart .. => do
    unless p.decl.body[pc]!.totalFork do throw "fork can refuse launch"
    let site ← Parallel.site p pc
    unless site.left.slots ++ site.right.slots == List.range p.decl.args.length do
      throw "fork operands must partition the entire frame in order"
    let (l,left) ← lookup site.left.name
    let (r,right) ← lookup site.right.name
    let cut := Capabilities.forkCut p site left.decl right.decl
    return .fork ((site.left.slots.length,cut.1.2),cut.2) l r site.both site.neither
  | .step (.call ..) .. => throw "call uses window preflight"
  | .step op a b =>
    if !rs.isEmpty then
      if let some v := variantOp? p.decl rs op then return .step (.inl (.system (.variant v))) a b
    let some op := operation p.decl op | throw "operation has no scheduler projection"
    return .step op a b
  | .fault => throw "explicit fault has no scheduler projection"

/-- Project one procedure. Variant calls share the same vacant scratch suffix. -/
partial def view (p : CheckedProc) (lookup : String → Result (Nat × CheckedProc))
    (rs : List Record := []) (scratch : Nat := 0) (kept : Option (Std.HashSet Nat) := none) : Certification.Result View := do
  let failed := Certification.Failure.mk p.decl.name
  if p.decl.nativeLeaf.isSome then throw (failed none "native leaf has no scheduler body")
  if p.decl.isMethod then throw (failed none "method requires a selected implementation")
  if let some s := p.decl.locals.find? (fun s => s.live || s.byteSource.isSome) then
    throw (failed none s!"procedure has an initialized local slot '{s.name}'")
  let (entry, exits) ← (boundaries p.decl rs scratch).mapError (failed none)
  let arity := p.decl.args.length
  let visible : Option (Nat → Bool) :=
    if p.decl.locals.isEmpty then none
    else if scratch == 0 then some fun i => i < arity
    else kept.map fun ids i => i < arity || ids.contains i
  let mut code : Array (Option Instruction) := Array.replicate p.code.size none
  let mut work := [0]
  while !work.isEmpty do
    let pc :: rest := work | break
    work := rest
    if code[pc]!.isSome then continue
    let lowered ← (instruction rs scratch p visible lookup pc).mapError (failed (some pc))
    code := code.set! pc (some lowered)
    work := lowered.destinations ++ work
  let locals := if scratch == 0 then [] else List.range' p.decl.args.length p.decl.locals.length
  return compact entry exits code locals

/-- Build the name table on the first call or fork. Keep thunk construction
    outside the specialized lookup so all sites share that table. -/
@[noinline] private def targets (graph : Core.Checked) : Thunk (Std.HashMap String (Nat × CheckedProc)) :=
  Thunk.mk fun _ => Std.HashMap.ofList (graph.procs.mapIdx fun id q => (q.decl.name, (id,q)))

/-- Retain a local if an operation uses it outside a word test or
    a pure write to that same slot. This includes variant payloads. -/
private def retained (p : CheckedProc) : Std.HashSet Nat := Id.run do
  let mut kept := {}
  if p.decl.locals.isEmpty then return kept
  let arity := p.decl.args.length
  for instr in p.code do
    let .step op .. := instr | continue
    if op matches .cmp .. then continue
    let dst := match op with | .set d _ | .bin _ d _ _ => some d | _ => none
    let keep := fun (ids : Std.HashSet Nat) i =>
      if i < arity || some i == dst then ids else ids.insert i
    kept := op.foldOperands kept (fun ids _ i => keep ids i)
      (fun ids arg => match arg with | .lit _ => ids | .reg i => keep ids i)
  return kept

def scratchSize (graph : Core.Checked) : Nat :=
  if graph.records.isEmpty || !graph.procs.any (fun q => q.decl.args.any (·.ty matches .named ..)) then 0
  else graph.procs.foldl (fun n q => max n q.decl.locals.length) 0

def ofChecked (graph : Core.Checked) (localDecisions := false) : Certification.Result (List View) :=
  let byName := targets graph
  let lookup := fun n => match byName.get[n]? with
    | some q => .ok q
    | none => .error s!"unknown procedure '{n}'"
  let scratch := scratchSize graph
  if !localDecisions then graph.procs.mapM (view · lookup graph.records scratch)
  else
    let frames := graph.procs.map (fun p => (p,retained p))
    let needed := if frames.all (·.2.isEmpty) then 0 else scratch
    frames.mapM fun (p,kept) => view p lookup graph.records needed (some kept)

end Vive.Frame.WordGraph
