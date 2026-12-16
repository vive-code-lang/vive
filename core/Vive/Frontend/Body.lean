-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
import Vive.Frontend.Header
import Vive.Source.Call
import Vive.Source.Targets
import Vive.Source.LayoutQuery
import Vive.Source.Syntax
import Vive.Core.ByteFields
import Vive.Core.LiteralTable
import Vive.Core.SourceScope
import Vive.Core.Syntax.CallResults
import Vive.Core.Syntax.Variants

/-! Resolve physical procedure bodies. Bind a source label at the current
    instruction position before expanding the statement on that line. -/
namespace Vive.Frontend
open Vive.Core
open Vive.SourceSlots (identifier)
open Header (Resolve slot)

/-- A layout query's type can be named `else`. Keep the operand
    distinct from a continuation after resolving the lexical name. -/
def layoutLine (line : Line) (op dst name : String) (edge : List String) (types : List Ty) : Line :=
  { line with content := .text (op :: dst :: SourceSlots.operandName name :: edge),
              resolvedCall := some types }

/-- Each worker keeps a distinct physical capture. An immutable incoming view
    can supply several descriptors of the same storage through the join. -/
def parallelInputs (p : Proc) (seen : List String) (actuals : List String) (ln : Line) :
    Proc × List String :=
  -- A total fork partitions the frame. An ordinary parallel cut can be sparse.
  if !ln.totalFork || p.args.any Slot.sharedViewInput then
    let (fresh,words) := collect seen p.locals.length actuals [] []
    (if fresh.isEmpty then p else {p with locals := p.locals ++ fresh},words)
  else (p,actuals)
where
  collect (used : List String) (n : Nat) (xs : List String) (fresh : List Slot) (words : List String) :
      List Slot × List String :=
    match xs with
    | [] => (fresh.reverse,words.reverse)
    | a :: rest =>
      let src := if used.contains a then p.args.findIdx? (fun s => s.name == a && s.sharedViewInput) else none
      match src with
      | none => collect (a :: used) n rest fresh (a :: words)
      | some i =>
        let name := s!"shared input {i} of parallel {p.body.size} at {n}"
        let slot := {name, ty := p.args[i]!.ty, live := true, byteSource := some (.input i), location := some ln.location}
        collect (a :: used) (n+1) rest (slot :: fresh) (name :: words)

namespace Body

def resolveCall (resolve : Resolve) (params : List String) (ln : Line) (target : String) : Result Line := do
  let (_, spellings) ← nameArg target
  return { ln with resolvedCall := some (← spellings.mapM (resolve params)) }

def appendInstruction (resolve : Resolve) (p : Proc) (ln : Line) : Result Proc := do
  let cut := fun args => Vive.Std.Primitives.grantCut? p.imports
    ((ln.content.before args).filter (Vive.Source.hasMarker · '@'))
  match ln.words with
  | "call" :: target :: args =>
    let line ← resolveCall resolve p.params {ln with grantCut := ← cut args} target
    if let .supplied c := ln.content then Syntax.appendSupplied p line c
    else Syntax.appendCall p line target args
  | "split.call" :: target :: args | "ranges.call" :: target :: args
  | "edit.call" :: target :: args | "window.call" :: target :: args =>
    let call ← resolveCall resolve p.params {ln with grantCut := ← cut args} target
    return {p with body := p.body.push call}
  | words =>
    if let op :: dst :: spelling :: edge := words then
      if (Vive.Source.LayoutQuery.fromOp? op).isSome then
        let t ← resolve p.params (SourceSlots.operandLabel spelling)
        return {p with body := p.body.push (layoutLine ln op dst spelling edge [t])}
    return {p with body := p.body.push ln}

/-- A fork partitions the frame explicitly, including empty partitions.
    An omitted parallel cut retains the implicit positional binding. -/
def parallelCut (partitioned : Bool) (args : List String) :=
  Vive.Source.Call.parse (if partitioned || !args.isEmpty then Vive.Source.Call.given args else [])

/-- The ordinary call checker sees all four pairs of worker exits and untouched dispatch refusal.
    Internal labels contain a space and cannot be targeted by source. -/
def appendParallel (resolve : Resolve) (p : Proc) (ln : Line) (words : List String) : Result Proc := do
  let (left, tail) ← Vive.Source.splitClause "|" words
  let (right, exits) ← Vive.Source.splitClause "->" tail
  let [both, leftOnly, rightOnly, neither, unstarted] := exits
    | throw "parallel requires both, left-only, right-only, neither and unstarted labels"
  let l :: largs := left | throw "parallel requires two named workers"
  let r :: rargs := right | throw "parallel requires two named workers"
  let (p,xs) := parallelInputs p [] largs ln
  let (p,ys) := parallelInputs p largs rargs ln
  let left := parallelCut ln.totalFork xs
  let right := parallelCut ln.totalFork ys
  let start := p.body.size
  let hidden := fun (suffix : String) => s!"parallel {start} {suffix}"
  let labels := [(hidden "left", start+1), (hidden "left yes", start+2), (hidden "left no", start+3)]
  -- An unconditional fork has no unstarted edge. In the serial
  -- Reference graph both gate results must therefore run the workers.
  let fallback := if ln.totalFork then hidden "left" else unstarted
  let first := ln.forTarget 0
  let leftSite ← resolveCall resolve p.params first l
  let rightSite ← resolveCall resolve p.params (ln.forTarget 1) r
  let invoke := fun (row : Line) target binding yes no =>
    {row with content := .invoke ⟨target,binding,.branch yes no⟩}
  let lines := #[{first with content := .text ["parallel dispatch","->",hidden "left",fallback]},
    invoke leftSite l left (hidden "left yes") (hidden "left no"),
    invoke rightSite r right both leftOnly, invoke rightSite r right rightOnly neither]
  return {p with body := p.body ++ lines, labels := labels.reverse ++ p.labels}

def appendStatement (resolve : Resolve) (records : List Record) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "match" :: "call" :: target :: rest =>
    return {p with body := p.body.push (← resolveCall resolve p.params {ln with content := "match call" :: target :: rest} target)}
  | "match" :: value :: arms => Syntax.Variants.matchValue records p ln (Syntax.Variants.matchSlot value) arms
  | "return" :: result :: arm :: fields =>
    return {p with body := (p.body.push {ln with content := ["inject",result,SourceSlots.operandName arm] ++ fields}).push {ln with content := ["return","ok"]}}
  | "call.isolated" :: name :: rest =>
    appendInstruction resolve p {ln with content := ln.content.asCall name rest [], isolatedCall := true}
  | "parallel" :: rest => appendParallel resolve p ln rest
  | "fork" :: left :: right :: rest => do
    let (actuals, exits) ← Vive.Source.splitClause "->" rest
    let [yes, no] := exits | throw "fork requires success and refusal labels"
    let binding := Vive.Source.Call.parse (Vive.Source.Call.given actuals)
    let leftSlots := binding.operands.getD []
    let rightSlots := Vive.Source.Call.remaining (p.args.map (·.name)) leftSlots
    let line := {ln with grantCut := ← Vive.Std.Primitives.grantCut? p.imports binding.grants, totalFork := true}
    appendParallel resolve p line ([left] ++ leftSlots ++ ["|",right] ++ rightSlots ++
      ["->",yes,no,no,no,no])
  | "tail" :: name :: args => do
    let yes := s!"tail success {p.body.size}"
    let no := s!"tail refusal {p.body.size}"
    let q ← appendInstruction resolve p {ln with content := ln.content.asCall name args ["->",yes,no], tailCall := true}
    return {q with labels := (no,q.body.size+1) :: (yes,q.body.size) :: q.labels
                   body := q.body ++ #[{ln with content := ["return","ok"]},{ln with content := ["return","err"]}]}
  | "tabulate" :: config =>
    if p.tabulate.isSome then throw s!"duplicate tabulate directive in '{p.name}'"
    unless p.body.isEmpty && p.labels.isEmpty do throw "tabulate must precede instructions and labels"
    let (width,count) ← match config with
      | [count] => pure (none,count)
      | [storage,count] => do pure (some (← tableWidth storage),count)
      | _ => throw "expected 'tabulate [u8|u16|u32|u64|word] count'"
    let some n := count.toNat? | throw s!"expected a decimal table count, got '{count}'"
    return { p with tabulate := some { count := n, width, sourceName := p.sourceName, location := ln.location } }
  | "locals" :: _ => throw "locals must precede instructions and labels"
  | first :: rest =>
    if first.startsWith "call.permit[" then
      let name :: args := rest | throw "restricted call requires a named target"
      let limit ← Syntax.limitFor p first (ln.content.before args)
      return ← appendInstruction resolve p {ln with content := ln.content.asCall name args [], effectLimit := some limit}
    if ["end", "import", "proc", "table", "map", "record", "resource"].contains first then throw s!"unexpected '{first}' in {p.name}"
    return ← appendInstruction resolve p ln
  | [] => return p

def appendLine (resolve : Resolve) (records : List Record) (p : Proc)
    (sourceLabels : Std.HashSet String) (ln : Line) : Result (Proc × Std.HashSet String) := do
  if let .invoke c := ln.content then
    let line ← resolveCall resolve p.params {ln with grantCut := ← Vive.Std.Primitives.grantCut? p.imports c.binding.grants} c.target
    return ({p with body := p.body.push line},sourceLabels)
  let (label, words) := Vive.Source.statement ln.words
  let some raw := label | return (← appendStatement resolve records p ln,sourceLabels)
  let label ← identifier raw
  let (present,sourceLabels) := sourceLabels.containsThenInsert label
  if present then throw s!"duplicate label '{label}' in {p.name}"
  let p := {p with labels := (label,p.body.size) :: p.labels}
  if words.isEmpty then return (p,sourceLabels)
  return (← appendStatement resolve records p {ln with content := ln.content.unmarked words},sourceLabels)

structure Reader where
  proc : Proc
  names : Std.HashSet String
  locals : Array Slot
  sourceLabels : Std.HashSet String
  priorities : List (List Nat) := []
  extents : FieldProjection.ExtentIndex

/-- A named home is a complete drop. Braces keep an
    opened owner's surviving fields in the same host effect scope. -/
def unwindGroups (slots homes : List String) (paths : Array String := #[]) : Result (List (List Nat)) := do
  let names := if paths.isEmpty then slots else slots ++ paths.toList
  let mut groups := []
  let mut fields : Option (List Nat) := none
  let mut parent : Option Nat := none
  let mut defaults := []
  for n in homes do
    match n,fields with
    | "{",none => fields := some []
    | "=",some [i] =>
      if parent.isSome || i >= slots.length then throw "expected one original home for an unwind group"
      parent := some i
      fields := some []
    | "}",some (i::rest) =>
      let order := (i::rest).reverse
      match parent with
      | none => groups := order :: groups
      | some home => defaults := (home,order) :: defaults
      fields := none
      parent := none
    | "{",_ | "}",_ => throw "expected a nonempty group of unwind places"
    | _,openFields =>
      -- Role slots use protected operand keys. Physical headers keep the original label.
      let i ← nameIndex "unwind place" (SourceSlots.operandName n) names <|>
        nameIndex "unwind place" (SourceSlots.operandLabel n) names
      match openFields with
      | some xs => fields := some (i::xs)
      | none => groups := [i] :: groups
  if fields.isSome then throw "expected } after unwind places"
  if defaults.isEmpty then return groups.reverse
  -- Only the complete physical frame knows the positions of signature
  -- groups and of locals that arrive on a backward edge.
  let parts := Std.HashSet.ofList (groups.flatten ++ defaults.flatMap Prod.snd)
  let positions := Std.HashMap.ofList defaults
  let mut tail := []
  for i in [:slots.length] do
    if let some group := positions[i]? then tail := group :: tail
    unless parts.contains i do tail := [i] :: tail
  return groups.reverse ++ tail

/-- Number projected places after the declarations until the checker
    has assigned a physical position to each opened field. -/
def order (p : Proc) (homes : List String) : Result (Option (Nat × Array String) × List (List Nat)) := do
  -- A parallel cut can append shared view descriptors after the first projected order.
  let (slots,known) := match p.priorityFields? with
    | some (first,paths) => (p.slots.take first,paths)
    | none => (p.slots,#[])
  let slots := slots.map (·.name)
  let mut paths := known
  for n in homes do
    let path := SourceSlots.operandName n
    if (FieldProjection.path? path).isSome && !slots.contains path && !paths.contains path then
      paths := paths.push path
  let priorities ← unwindGroups slots homes paths
  return (if paths.isEmpty then none else some (slots.length,paths), priorities)

def start (p : Proc) : Reader :=
  ⟨p, Std.HashSet.ofList (p.slots.map (·.name)), p.locals.toArray, {}, [], ⟨_,rfl⟩⟩

def localSlot (resolve : Resolve) (params : List String) (loc token : String) : Result Slot := do
  if token.contains '=' then
    let [name,symbol] := token.splitOn ":bytes=" | throw s!"expected NAME:bytes=SYMBOL, got '{token}'"
    unless Identifier.valid name true && Identifier.valid symbol do
      throw "a static byte binding requires a local name and a data symbol"
    return { name, ty := .bytes, live := true, location := some loc,
             byteSource := some (.literal { data := #[], linked := some (symbol,0) }) }
  return {(← slot resolve params loc token) with live := false}

def declare (resolve : Resolve) (r : Reader) (loc : String) (words : List String) : Result Reader := do
  let readSlot (token : String) : Result Slot := do
    if token.front == '`' then
      let key := token.takeWhile (· != ':')
      if let some label := SourceSlots.operandLabel? key then
        -- A saved role body has no lowering metadata for its locals.
        if r.proc.takenInputs?.isSome || r.proc.sourceSlots.contains (key,label) then
          let slot ← localSlot resolve r.proc.params loc (label ++ token.drop key.length)
          return {slot with name := key}
    localSlot resolve r.proc.params loc token
  let extra ← problemAt loc do
    (Source.sharedTypes (← Source.Signature.items words)).mapM readSlot
  let mut names := r.names
  let mut locals := r.locals
  for s in extra do
    if names.contains s.name then throw s!"{loc}: duplicate slot name '{s.name}'"
    names := names.insert s.name
    locals := locals.push s
  return {r with names, locals}

def step (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (r : Reader) (ln : Line) : Result Reader := do
  let mut p := r.proc
  if r.sourceLabels.isEmpty && p.body.isEmpty then
    if let "locals" :: ws := ln.words then
      if r.priorities.isEmpty then return ← declare resolve r ln.location ws
    p := {p with locals := r.locals.toList}
  if let .text ("unwind" :: homes) := ln.content then
    if homes.isEmpty || !r.priorities.isEmpty then throw s!"{ln.location}: expected one unwind list before a call or fault"
    let (priorityFields?,priorities) ← problemAt ln.location <| order p homes
    return {r with proc := {p with priorityFields?}, priorities}
  -- Drop the reader’s reference to p.body so appendLine can extend it in place.
  let ⟨_,names,locals,sourceLabels,priorities,extents⟩ := r
  let extents := if !fields.isEmpty && p.body.isEmpty then FieldProjection.extentIndex p else extents
  let declared := p.locals
  let (next,labels) ← problemAt ln.location do
    let ln ← if priorities.isEmpty then pure ln else do
      unless Source.Targets.unwindSite ln.content do throw "unwind must immediately precede a call or fault"
      pure {ln with priorities}
    let line ← if fields.isEmpty then pure ln else
      ByteFields.resolveLine fields (extents.val records p) ln
    appendLine resolve records p sourceLabels line
  -- Parallel cuts can append private captures to the declaration.
  let extents := if fields.isEmpty || withPtrEq declared next.locals
      (fun _ => declared.length == next.locals.length) (by intro h; rw [h,beq_self_eq_true]) then
    extents else FieldProjection.extentIndex next
  return ⟨next,names,locals,labels,[],extents⟩

def finish (loc : String) (p : Proc) : Result Proc := do
  if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
  if p.labels.any (fun l => l.2 ≥ p.body.size) then throw s!"{loc}: label without an instruction in {p.name}"
  return {p with labels := p.labels.reverse}

def read (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (loc : String) (p : Proc) (body : Array Line) : Result Proc := do
  let r ← body.foldlM (step resolve records fields) (start p)
  unless r.priorities.isEmpty do throw s!"{loc}: unwind must immediately precede a call or fault"
  finish loc r.proc

end Body
end Vive.Frontend
