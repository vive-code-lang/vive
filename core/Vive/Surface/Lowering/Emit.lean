-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass
import Vive.Source.Call
import Vive.Source.Syntax
import Vive.Surface.Types
import Vive.Surface.Frame.Observations
import Vive.Surface.Layout
import Vive.Surface.Provider.Plans
import Vive.Surface.Bounds
import Vive.Surface.Ownership.Model

namespace Vive.Surface

/-- One constructor projects its payload onto the live slots of one physical call edge. -/
structure ExitProjection where
  success : Bool
  tag : Nat
  payload : Array String := #[]
  deriving Inhabited

/-- Source parameters group the physical frame in source order. The Core argument and
    result slot names can differ from those in the logical declaration. -/
structure ProcedureLayout where
  name : String := ""
  frame : Source.Signature := default
  inputs : Array (Array String) := #[]
  outputs : Array String := #[]
  ownerViews : Array Nat := #[]
  isPrivate : Bool := false
  checkedInputs : Bool := false
  exits : Option (Array ExitProjection) := none
  deriving Inhabited

namespace Lowering
open Vive.Source (Line Signature Formal)

inductive Kind where
  | word | boolean | bytes | mutableBytes | words | composite | place
  deriving BEq, Inhabited, Repr

/-- Copyable Surface values are transported in one or more word slots. -/
def Kind.isWordValue (k : Kind) := k matches .word | .boolean | .composite

structure Binding where
  name : String
  kind : Kind
  -- Arguments can share their incoming place until reassignment; view places stay borrowed.
  immutable : Bool := false
  upper : Nat := 2^64-1
  tail : Array String := #[]
  type : Option Ty := none
  deriving Inhabited

structure Value where
  operand : String
  kind : Kind := .word
  literal : Option Nat := none
  upper : Nat := wordMax
  lower : Nat := 0
  tail : Array String := #[]
  deriving Inhabited

def constant (n : Nat) (kind : Kind := .word) : Value := {operand := toString n, kind, literal := some n, upper := n, lower := n}
abbrev limit := wordMax

/-- Internal lexical physical homes; checked return-site facts grant exit. -/
structure ResidentExit where
  fact : ResidentSite
  resident : String
  parent : String
  adapter : String
  releaseAdapter : Bool
  site : Site
  loop : Option (String × String)
  deriving Inhabited

structure Context where
  path : String
  name : String
  peers : Std.HashMap String Signature
  reserved : Std.HashSet String
  result : String
  assigned : Std.HashSet String
  loops : Option (String × String) := none
  types : TypeEnv := {}
  fn : Option CheckedFunction := none
  layout : ProcedureLayout := {}
  links : Std.HashMap String ProcedureLayout := {}
  providers : Std.HashMap String Provider.CallPlan := {}
  /-- Supplied for complete source modules; includes loaded provider symbols that
      have no standalone Surface binding. Other callers use their physical layouts. -/
  procedureNames : Option (Std.HashSet String) := none
  /-- Checked per-call owning actuals, keyed by source call site. -/
  ownerOperands : Ownership.OperandTemps := {}
  hasOwners : Bool := false
  hasHosts : Bool := false
  failure : Option String := none
  residentExits : List ResidentExit := []
  hostOperands : Array (Site × String) := #[]
  deriving Inhabited

def Context.physicalNames (c : Context) : Std.HashSet String := Id.run do
  if let some occupied := c.procedureNames then return occupied
  let mut names := c.reserved
  for (n,l) in c.links do names := (names.insert n).insert l.name
  for (n,p) in c.providers do names := (names.insert n).insert p.callee
  for (n,_) in c.peers do names := names.insert n
  return names

/-- A pending duty has no trap continuation until the call takes it.
    A marked owner also carries a finalizer policy for ordinary errors. -/
structure OwnerCleanup where
  home : String
  trap : Option String
  onError : Option (Ty × Ownership.FailurePolicy) := none
  deriving Inhabited, BEq

/-- Branches snapshot the physical cleanup stack, innermost owner first. -/
structure Cleanup where
  owners : List OwnerCleanup := []
  deriving Inhabited, BEq

def Cleanup.hasScopes (c : Cleanup) := c.owners.any (·.onError.isSome)

structure Build extends Cleanup where
  observed : Option Frame.Observed := none
  vars : ScopedBindings Binding := {}
  scope : Std.HashSet String := {}
  mutableHomes : Std.HashSet String := {}
  locals : Array String := #[]
  lines : Array Line := #[]
  helpers : Array Source.Declaration := #[]
  serial : Nat := 0
  bounds : Bounds := {}
  differences : Std.HashMap String (String × Nat) := {}
  quotients : Std.HashMap String Quotient := {}
  products : Std.HashMap String Capacity := {}
  returned : Std.HashMap Nat String := {}
  hostCaptures : Array (Site × String) := #[]
  releaseLabels : Std.HashMap (String × String) String := {}
  releaseEdges : Array (Site × String × List String × String) := #[]
  refusalUsed : Bool := false
  deriving Inhabited

def writes (xs : Array Stmt) : Std.HashSet String := Id.run do
  let mut found := {}
  let mut pending := xs.toList
  while !pending.isEmpty do
    let st := pending.head!
    pending := pending.tail!
    match st with
    | .assign t _ | .assignField t .. => found := found.insert t.text
    | .branch _ yes no => pending := yes.toList ++ no.toList ++ pending
    | .loop _ body | .count _ _ body | .patternBind _ _ _ body | .taskScope _ body =>
      pending := body.toList ++ pending
    | .matchValue _ _ arms =>
      for (_,_,body) in arms do pending := body.toList ++ pending
    | _ => pure ()
  return found

abbrev Emit := ReaderT Context (Pass Build)

def problem (s : Site) (code message : String) : Emit α := do
  let c ← read
  throw s!"{c.path}:{s.line}:{s.column}: {code}: {message}"

private def emitInstruction (s : Site) (words : Source.Instruction) : Emit Unit := do
  let path := (← read).path
  modify fun b => {b with lines := b.lines.push ⟨s.line,words,some path,s.column⟩}

def emit (s : Site) (words : List String) := emitInstruction s (.ofWords words)

def emitInvocation (s : Site) (target : String) (args : List String) (edge : Core.Check.Continuation) :=
  emitInstruction s (.invoke ⟨target,Source.Call.parse args,edge⟩)

def fresh : Emit String := do
  let c ← read
  let mut n := (← get).serial
  let mut name := s!"_s{n}"
  while c.reserved.contains name do
    n := n+1
    name := s!"_s{n}"
  modify fun b => {b with serial := n+1}
  return name

def localSlot (suffix : String) : Emit String := do
  let n ← fresh
  modify fun b => {b with locals := b.locals.push (n++suffix)}
  return n

def slot := localSlot ":word"

def mark (s : Site) (label : String) := emit s [label++":"]
def jump (s : Site) (label : String) := emit s ["jump",label]

def ownerRefusal (site : Option Site := none) : Emit String := do
  if let some label := (← read).failure then return label
  if let some owner := (← get).owners.head? then
    let some label := owner.trap
      | problem (site.getD (← read).fn.get!.decl.name.toSite) "S_RESOURCE" Ownership.pendingTrapMessage
    return label
  modify fun b => {b with refusalUsed := true}
  return "_refused"

private def releaseOnFailure (site : Site) (op handle next : String) : Emit String := do
  let key := (handle,next)
  if let some label := (← get).releaseLabels[key]? then return label
  let label ← fresh
  modify fun b => {b with releaseLabels := b.releaseLabels.insert key label,
                          releaseEdges := b.releaseEdges.push (site,label,[op,handle],next)}
  return label

/-- After any transfers, unwind lexical borrows before the owners still live
    at this instruction. Only identical continuations share cleanup labels. -/
def refusal (site : Option Site := none) : Emit String := do
  let mut next ← ownerRefusal site
  for loan in (← read).residentExits.reverse do
    if loan.releaseAdapter then next ← releaseOnFailure loan.site "drop" loan.adapter next
    next ← releaseOnFailure loan.site "drop" loan.resident next
  for (site,handle) in (← get).hostCaptures ++ (← read).hostOperands do
    next ← releaseOnFailure site "clear" handle next
  return next

def emitReleases : Emit Unit := do
  for (site,label,command,next) in (← get).releaseEdges.reverse do
    mark site label
    emit site command
    jump site next

structure CallWindow where
  opcode : String
  child : String
  parent : String
  first : String
  count : String

/-- A failed open owns only the preceding windows. Chain their cleanup in
    reverse acquisition order. The callee's two exits release the whole set. -/
def openWindows (s : Site) (windows : Array CallWindow) : Emit Unit := do
  if windows.isEmpty then return
  let parent ← refusal
  let mut failure := parent
  for (w,i) in windows.zipIdx do
    emit s [w.opcode,w.child,w.parent,w.first,w.count,"else",failure]
    if i+1 < windows.size then
      let cleanup ← fresh
      let opened ← fresh
      jump s opened
      mark s cleanup
      emit s ["drop",w.child]
      jump s failure
      mark s opened
      failure := cleanup

def closeWindows (s : Site) (windows : Array CallWindow) : Emit Unit := do
  for w in windows.reverse do emit s ["drop",w.child]

def findVar (t : Token) : Emit Binding := do
  let some v := (← get).vars[t.text]? | problem t.toSite "S_NAME" s!"unknown binding '{t.text}'"
  return v

def bind (t : Token) (v : Binding) : Emit Unit := do
  if (← get).scope.contains t.text then problem t.toSite "S_DUPLICATE" s!"duplicate local binding '{t.text}'"
  let assigned := (← read).assigned.contains t.text
  modify fun b =>
    let mutableHomes := if assigned then
      v.tail.foldl (fun homes name => homes.insert name) (b.mutableHomes.insert v.name)
      else b.mutableHomes
    let observed := b.observed.map fun o => {o with homes := o.homes.push ((t.toSite.key,t.text),v.name :: v.tail.toList)}
    {b with vars := b.vars.insert t.text v, scope := b.scope.insert t.text, mutableHomes, observed}

def withScope (action : Emit Bool) : Emit Bool := do
  let {vars, scope, toCleanup, ..} ← get
  modify fun b => {b with scope := {}}
  let r ← action
  modify fun b => {b with vars, scope, toCleanup := if r then b.toCleanup else toCleanup}
  return r

/-- Start each arm with the same bounds and cleanup duties. The checker
    requires continuing arms to agree on their duties. Saving only these
    fields lets the emitted lines and slots grow in place. -/
def joinArms (site : Site) (arms : Array (Token × Array Token × Array Stmt))
    (arm : Token → Array Token → Array Stmt → Emit Bool) : Emit Bool := do
  let {toCleanup, bounds, ..} ← get
  let done_ ← fresh
  let mut joined := none
  for (tag,names,body) in arms do
    modify fun b => {b with toCleanup, bounds}
    if ← withScope (arm tag names body) then
      joined := some (← get).toCleanup
      jump tag.toSite done_
  if joined.isSome then mark site done_
  modify fun b => {b with toCleanup := joined.getD toCleanup, bounds := bounds.afterWrite}
  return joined.isSome

def typed (s : Site) (v : Value) (k : Kind) : Emit Value := do
  unless v.kind == k do problem s "S_TYPE" "operand has the wrong Surface type"
  return v

def Value.operands (v : Value) : Array String := #[v.operand] ++ v.tail

def Value.ofOperands (xs : Array String) (k : Kind := .composite) : Value :=
  {operand := xs[0]?.getD "", tail := xs.extract 1 xs.size, kind := k}

def Binding.operands (b : Binding) : Array String := #[b.name] ++ b.tail

def addHelper (d : Source.Declaration) : Emit Unit := modify fun b => {b with helpers := b.helpers.push d}

def typeOf? (e : Expr) : Emit (Option Ty) := do
  return (← read).fn.bind fun f => (f.exprs[e.site.key]?).map (·.type)

def kindOf (e : TypeEnv) : Ty → Kind
  | .named "Bool" => .boolean
  | .view .bytes => .bytes | .view .mutableBytes => .mutableBytes | .view .words => .words
  | t => if e.isScalar t || t == .rawWord then .word else if (Ownership.coreType? e t).isSome then .place else if e.isRecord t || e.isOutcome t then .composite else .place

abbrev coreKind := Layout.carrier

def moveTo (s : Site) (dst src : String) (carrier : String := "word") : Emit Unit := do
  if dst != src then emit s (if carrier == "word" then ["set",dst,src] else ["move",src,dst])

end Lowering
end Vive.Surface
