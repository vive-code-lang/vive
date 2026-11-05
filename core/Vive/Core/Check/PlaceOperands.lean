-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.SourceScope
import Vive.Core.FieldProjection
import Vive.Core.Check.Operands
import Vive.Core.ValueInputs
import Vive.Source.Call

namespace Vive.Core.Check.PlaceOperands

/-- Each opened product is a partition of its original storage. The leaf slots
    use ordinary per-edge custody, including until a consumed field is refilled. -/
structure Product where
  parent : Nat
  fields : List Nat
  deriving Inhabited, Repr

structure Plan where
  products : List Product := []
  deriving Inhabited

private structure Builder where
  slots : Array Slot
  plan : Plan := {}
  before : Array Line := #[]

private def Builder.index (b : Builder) (name : String) : Result Nat :=
  (b.slots.findIdx? (·.name == name)).elim (.error s!"unknown slot '{name}'") .ok

private def Builder.expose (b : Builder) (records : List Record) (d : Proc) (root : Nat) :
    Result (Builder × List Nat) := do
  if let some part := b.plan.products.find? (·.parent == root) then return (b,part.fields)
  let parent := b.slots[root]!
  let .named n args := parent.ty | throw s!"'{parent.name}' has no fields"
  let some r := records.find? (·.name == n) | throw s!"unknown type '{n}'"
  unless r.canOpenFrom (some d.origin) && r.cases.isEmpty do throw s!"'{n}' does not expose writable fields here"
  let fields := r.fieldsAt args
  let children := fields.zipIdx.map fun (f,j) =>
    let anchor := if (f.ty.scopeRoot? records).isNone then none
      else if r.pairIndices?.any (·.2 == j) then parent.secondView else parent.loanFrom
    ({ name := parent.name ++ "." ++ f.name, ty := f.ty, location := f.location, loanFrom := anchor
       placeHome := some (root,j) } : Slot)
  let indices := List.range' b.slots.size fields.length
  return ({b with
    slots := b.slots ++ children.toArray
    plan := ⟨b.plan.products ++ [⟨root,indices⟩]⟩},indices)

private def Builder.place (b : Builder) (rs : List Record) (d : Proc) (root : Nat)
    (fields : List String) : Result (Builder × Nat) :=
  fields.foldlM (init := (b,root)) fun (state,parent) field => do
    let (i,_) ← FieldProjection.field rs d.origin state.slots[parent]!.ty field
    let (state,children) ← state.expose rs d parent
    return (state,children[i]!)

private def actual (records : List Record) (d : Proc) (site : Line) (b : Builder)
    (token : String) (formal : Option Slot) (byValue : Bool) : Result (Builder × String) := do
  let some (name,fields) := FieldProjection.path? token | return (b,token)
  let some base := b.slots.find? (·.name == name) | return (b,token)
  unless (base.ty matches .named .. | .ref (.named ..)) do return (b,token)
  let root ← b.index name
  let ty := b.slots[root]!.ty
  let shared := ty matches .ref _
  let wantsRef := formal.any (fun s => s.ty matches .ref _)
  let mutable := !shared && (fields.foldlM (m := Option) (init := ty) fun t f => do
    let .named n args := t | none
    let r ← records.find? (·.name == n)
    guard (r.canOpenFrom (some d.origin) && r.cases.isEmpty)
    return (← (r.fieldsAt args).find? (·.name == f)).ty).isSome
  if mutable && !wantsRef && !byValue then
    let (state,i) ← b.place records d root fields
    return (state,state.slots[i]!.name)
  let (_,t) ← FieldProjection.resolve records d.origin ty fields
  let temp := FieldProjection.actual token (site.words[1]?.getD "") b.slots.size
  if wantsRef then
    let slot : Slot := {name := temp, ty := .ref t, location := some site.location}
    let op := {site with words := ["borrow place",temp,name] ++ fields}
    return ({b with slots := b.slots.push slot, before := b.before.push op}, temp)
  unless (t.useParams records .duplicate).isSome do throw s!"'{token}' cannot be copied from a shared place"
  let slot : Slot := {name := temp, ty := t, location := some site.location}
  let op := {site with words := ["read place",temp,name] ++ fields}
  return ({b with slots := b.slots.push slot, before := b.before.push op},temp)

def prepare (records : List Record) (scope : ProcedureScope) (d : Proc) (matchResults : Std.HashSet String) : Result (Proc × Plan) := do
  let relevant := fun (l : Line) => match l.words with
    | "read place" :: _ | "borrow place" :: _ | "end loans" :: _ => false
    | _ :: args => args.any fun a => (FieldProjection.path? a).any fun (root,_) =>
        FieldProjection.recordReceiver d root && !d.slots.any (·.name == a)
    | [] => false
  if !d.body.any relevant then return (d,{})
  let mut b : Builder := ⟨(ValueInputs.bodyScope d).slots.toArray,{},#[]⟩
  let mut starts := #[]
  let mut lines := #[]
  for line in d.body do
    starts := starts.push lines.size
    if !relevant line then
      lines := lines.push line
      continue
    let (next,words) ← problemAt line.location do
      match line.words with
      | "call" :: callee :: rest =>
        let name := (← nameArg callee).1
        let target ← scope.resolve d.origin name
        let (head,tail) := rest.span fun a => a != "else" && a != "->" && a != "?"
        let call := Vive.Source.Call.parse head
        let tokens ← call.bind name (ValueInputs.bindings d) target.args.length
        let mut state := {b with before := #[]}
        let mut args := #[]
        for (s,f) in tokens.zip target.args do
          let (next,token) ← actual records d line state s (some f) (target.valueInputs.contains f.name)
          state := next
          args := args.push token
        for name in tokens do
          if matchResults.contains name then
            let index ← state.index name
            let rename := fun n => (tokens.zip args.toList).lookup n |>.getD n
            let slot := state.slots[index]!
            let result := {slot with loanFrom := slot.loanFrom.map rename, secondView := slot.secondView.map rename
                                     otherOrigins := slot.otherOrigins.map rename}
            state := {state with slots := state.slots.set! index result}
        return (state,["call",callee] ++ args.toList ++ call.grants ++ tail)
      | [op,dst,arg] => do
        if ["ref.local","set","dup"].contains op && !(FieldProjection.candidate dst) then
          if let some (root,fields) := FieldProjection.path? arg then
            return ({b with before := #[]},[if op == "ref.local" then "borrow place" else "read place",dst,root] ++ fields)
        let (state,out) ← actual records d line {b with before := #[]} dst none false
        let (state,input) ← actual records d line state arg none (op == "set" || op == "dup")
        return (state,[op,out,input])
      | cmd :: args =>
        let (state,args) ← args.zipIdx.foldlM (init := ({b with before := #[]},[])) fun (state,names) (tok,pos) => do
          let snapshot := (cmd == "set" || cmd == "dup") && pos == 1
          let (state,n) ← actual records d line state tok none snapshot
          return (state,n :: names)
        return (state,cmd :: args.reverse)
      | [] => return (b,[])
    b := next
    lines := (lines ++ b.before).push {line with words}
  let normalized := if b.plan.products.isEmpty then lines else lines.map fun l => Id.run do
    let op :: name :: root :: fields := l.words | return l
    unless op == "read place" || op == "borrow place" do return l
    let mut base := root
    let mut tail := fields
    for component in fields do
      let child := base ++ "." ++ component
      unless b.slots.any (·.name == child) do break
      base := child
      tail := tail.drop 1
    return {l with words := [op,name,base] ++ tail}
  let locals := if matchResults.isEmpty then d.locals else d.locals.zipIdx.map fun (s,i) =>
    if matchResults.contains s.name then b.slots[d.args.length+i]! else s
  let extra := b.slots.extract d.slots.length b.slots.size
  return ({d with
    locals := locals ++ extra.toList, body := normalized
    labels := d.labels.map fun (label,pc) => (label,starts[pc]!)},b.plan)

private structure Transfer where
  parent : Nat
  before : Bool
  yes : Bool
  no : Bool

private def transfers (plan : Plan) (scope : ProcedureScope) (d : Proc) : Instr → List Transfer
  | .ret ok => d.args.zipIdx.filterMap fun (s,i) =>
    if plan.products.any (·.parent == i) && d.liveOnExit ok s then some ⟨i,true,false,false⟩ else none
  | .step (.call name _ args _) .. => Id.run do
    let some target := (scope.procs.find? (·.name == name)) | return []
    return (args.zip target.args).filterMap fun (i,s) =>
      if plan.products.any (·.parent == i) then some ⟨i,s.live,target.liveOnExit true s,target.liveOnExit false s⟩
      else none
  | .step op .. => op.foldOperands [] (fun ts role i =>
    if !plan.products.any (·.parent == i) || ts.any (fun (e : Transfer) => e.parent == i) then ts else
    let input := role matches .read | .take | .update | .address
    let output := role matches .read | .write | .update | .address
    ⟨i,input,output,input⟩ :: ts) (fun ts _ => ts)
  | _ => []

private partial def parts (plan : Plan) (i : Nat) (pack : Bool) : List Op :=
  match plan.products.find? (·.parent == i) with
  | none => []
  | some p =>
    let children := p.fields.flatMap (fun child => parts plan child pack)
    if pack then children ++ [.pack i p.fields] else .unpack i p.fields :: children

private def source (names : Array Slot) (loc : String) (op : Op) : Line :=
  let words := match op with
    | .pack i fs => "pack" :: names[i]!.name :: fs.map (names[·]!.name)
    | .unpack i fs => "unpack" :: names[i]!.name :: fs.map (names[·]!.name)
    | _ => []
  {location := loc, words}

private inductive Target where
  | original (pc : Nat)
  | inserted (pc : Nat)
  deriving Inhabited

private def Target.resolve (starts : Array Nat) : Target → Nat
  | .original pc => starts[pc]!
  | .inserted pc => pc

private structure Block where
  ops : Array Instr := #[]
  lines : Array Line := #[]
  links : List (Nat × Target × Target) := []

private def Block.edge (b : Block) (actions : List Op) (target : Nat) (slots : Array Slot)
    (loc : String) : Target × Block := Id.run do
  if actions.isEmpty then return (.original target,b)
  let mut out := b
  for action in actions do
    let pc := out.ops.size
    out := {out with ops := out.ops.push (.step action (pc+1) (pc+1)), lines := out.lines.push (source slots loc action)}
  let exit := Target.original target
  return (.inserted b.ops.size,{out with links := (out.ops.size-1,exit,exit) :: out.links})

/-- Ordinary block edges carry the open fields. Whole-value instructions
    materialize a product for their duration. Both exits restore the callee's
    declared state. Reading an incomplete product fails ordinary pack admission. -/
def lower (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr) : Proc × Array Instr := Id.run do
  if plan.products.isEmpty then return (d,code)
  let frame := ValueInputs.bodyScope d
  let slots := frame.slots.toArray
  let entry := d.args.zipIdx.flatMap fun (s,i) => if s.live then parts plan i false else []
  let mut b : Block := {
    ops := entry.zipIdx.toArray.map fun (op,i) => .step op (i+1) (i+1)
    lines := (entry.map (source slots d.location)).toArray }
  let mut starts := #[]
  for (ins,pc) in code.toList.zipIdx do
    starts := starts.push b.ops.size
    let line := d.body[pc]!
    let ts := transfers plan scope frame ins
    for op in ts.flatMap (fun t => if t.before then parts plan t.parent true else []) do
      let next := b.ops.size+1
      b := {b with ops := b.ops.push (.step op next next), lines := b.lines.push (source slots line.location op)}
    let atOp := b.ops.size
    b := {b with ops := b.ops.push ins,lines := b.lines.push line}
    match ins with
    | .step op yes no =>
      let arms := fun (ok : Bool) => ts.flatMap fun t => if (if ok then t.yes else t.no) then parts plan t.parent false else []
      let (a,body) := b.edge (arms true) yes slots line.location
      let (c,body) := if op.canTakeFailure then body.edge (arms false) no slots line.location else (a,body)
      b := {body with links := (atOp,a,c) :: body.links}
    | .jump dest => b := {b with links := (atOp,.original dest,.original dest) :: b.links}
    | _ => pure ()
  let mut ops := b.ops
  for (i,a,c) in b.links do
    match ops[i]! with
    | .step op .. => ops := ops.set! i (.step op (a.resolve starts) (c.resolve starts))
    | .jump _ => ops := ops.set! i (.jump (a.resolve starts))
    | _ => pure ()
  return ({d with body := b.lines, labels := d.labels.map fun (n,i) => (n,starts[i]!)},ops)

end Vive.Core.Check.PlaceOperands
