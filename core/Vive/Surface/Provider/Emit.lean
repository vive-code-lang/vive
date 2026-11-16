-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider
import Vive.Surface.Host
import Vive.Surface.Lowering.Numeric

namespace Vive.Surface.Lowering

private def hostPath? (e : Expr) : Emit (Option Host.Path) := do
  let c ← read; let b ← get
  let localType := fun n => (b.vars[n]?.bind (·.type)) <|> (c.fn.bind fun f => (f.params.find? (·.1 == n)).map (·.2))
  match Host.resolve c.types.hosts localType e with
  | .ok p => pure p
  | .error reason => problem e.site "S_TYPE" reason

private def clearHosts (site : Site) (homes : Array String) : Emit Unit := do
  for h in homes.reverse do emit site ["clear",h]

private def snapshotWord (eval : Expr → Emit Value) (e : Expr) : Emit String := do
  let v ← eval e
  let snapshot ← slot
  emit e.site ["set",snapshot,v.operand]
  if let some t ← typeOf? e then guardScalar e.site t snapshot
  return snapshot

/-- Only the index expression is evaluated between a cleanup label and its join.
    A later host getter cannot reorder an earlier one. -/
private def readHost (eval : Expr → Emit Value) (p : Host.Path) (previous : Array String := #[]) :
    Emit (String × Array String) := do
  let mut current := (← findVar p.root).name
  let mut handles := previous
  for step in p.steps do
    match step with
    | .field s owner member ty =>
      let some storage := Host.storage ty | problem s "S_TYPE" "unsupported host field"
      let next ← localSlot ((if storage == "word" then ":" else "?:") ++ storage)
      emit s ["field",next,current,owner ++ "." ++ member]
      if storage != "word" then handles := handles.push next
      current := next
    | .length s =>
      let next ← slot
      emit s ["len",next,current]
      current := next
    | .index s e ty =>
      let some storage := Host.storage ty | problem s "S_TYPE" "unsupported host element"
      let next ← localSlot ("?:" ++ storage)
      let outer ← refusal; let fail ← fresh; let proceed ← fresh
      let snapshot ← withReader (fun c => {c with failure := some fail}) (snapshotWord eval e)
      emit s ["get",next,current,snapshot,"else",fail]
      jump s proceed
      mark s fail; clearHosts s handles; jump s outer
      mark s proceed
      handles := handles.push next
      current := next
  return (current,handles)

private def hostValue? (eval : Expr → Emit Value) (e : Expr) : Emit (Option Value) := do
  if let .binary op lhs rhs := e then
    if op.text == "==" || op.text == "!=" then
      let some left ← hostPath? lhs | return none
      if left.type != .text then return none
      let some right ← hostPath? rhs | problem op.toSite "S_TYPE" "host text equality requires two host text paths"
      unless right.type == .text do problem op.toSite "S_TYPE" "host text equality requires two host text paths"
      let (a,first) ← readHost eval left
      let (b,holds) ← readHost eval right first
      let yes ← fresh; let no ← fresh; let finish ← fresh; let word ← slot
      emit op.toSite ["str-eq",a,b,"->",yes,no]
      mark op.toSite yes; emit op.toSite ["set",word,if op.text == "==" then "1" else "0"]; jump op.toSite finish
      mark op.toSite no; emit op.toSite ["set",word,if op.text == "==" then "0" else "1"]
      mark op.toSite finish; clearHosts op.toSite holds
      return some {operand := word, kind := .boolean, upper := 1}
  if !(e matches .field .. | .index ..) then return none
  let some p ← hostPath? e | return none
  let (carrier,holds) ← readHost eval p
  if p.type == .named "Bool" then
    let word ← slot
    emit e.site ["bool-word",word,carrier]
    clearHosts e.site holds
    return some {operand := word, kind := .boolean, upper := 1}
  unless p.type == .rawWord do problem e.site "S_VIEW" "host handles require an explicit capture or a text comparison"
  clearHosts e.site holds
  return some {operand := carrier}

private structure Window where
  opcode : String
  child : String
  parent : String
  first : String
  count : String

private def borrowArgument (eval : Expr → Emit Value) (e : Expr) (carrier : Core.Ty) :
    Emit (String × Option Window) := do
  let .window root s first stop := e | do
    let actual ← eval e
    if carrier == .bytes && (← typeOf? e) == some (.view .mutableBytes) then
      let extent ← slot
      emit e.site ["bytes.len",extent,actual.operand]
      let child ← localSlot "?:bytes"
      return (child,some ⟨"bytes.window",child,actual.operand,"0",extent⟩)
    return (actual.operand,none)
  let .name t := root | problem s "S_VIEW" "window must name its incoming root"
  let original := (← findVar t).name
  let start ← snapshotWord eval first
  let past ← snapshotWord eval stop
  let n ← slot
  let len ← slot
  emit s ["le",start,past,"else",← refusal]
  emit s [if carrier == .span then "span.len" else "bytes.len",n,original]
  emit s ["le",past,n,"else",← refusal]
  emit s ["sub",len,past,start]
  let child ← localSlot ("?:" ++ carrier.spelling)
  return (child,some ⟨if carrier == .span then "span.open" else "bytes.window", child,original,start,len⟩)

private def writeWords (s : Site) (dest src : Array String) : Emit Unit := do
  for (d,i) in dest.zipIdx do emit s ["set",d,src[i]?.getD "0"]

private def logicalTag (s : Site) (arms : Array (String × Array Ty)) (name : String) : Emit Nat := do
  let some i := arms.findIdx? (·.1 == name) | problem s "S_LIBRARY" s!"missing Source constructor '{name}'"
  return i

/-- Grade a single selected alternative before making its padded Source value visible. -/
private def guardFields (s : Site) (types : Array Ty) (values : Array String) : Emit Unit := do
  for (ty,w) in types.zip values do guardScalar s ty w

private def emitCall (eval : Expr → Emit Value) (s : Site) (args : Array Expr)
    (plan : Provider.CallPlan) (result : Ty) : Emit Value := do
  let env := (← read).types
  let mut homes := Array.replicate plan.formals.size ""
  let mut span : Option Window := none
  for (arg,i) in args.zip plan.inputs do
    let some f := plan.formals[i]? | problem s "S_LIBRARY" "invalid provider input position"
    if f.ty == .word then homes := homes.set! i (← snapshotWord eval arg)
    else if f.ty.isMemoryView then
      let (v,win) ← borrowArgument eval arg f.ty
      span := span <|> win
      homes := homes.set! i v
    else homes := homes.set! i (← eval arg).operand
  for (f,i) in plan.formals.zipIdx do
    if !f.entry then homes := homes.set! i (← localSlot ("?:" ++ f.ty.spelling))
  if let some win := span then emit s [win.opcode,win.child,win.parent,win.first,win.count,"else",← refusal]
  let yes ← fresh; let no ← fresh; let finish ← fresh
  emit s (["call",plan.callee] ++ homes.toList ++ ["->",yes,no])
  if let some stored := plan.stored then
    mark s no; jump s (← refusal); mark s yes
    if env.ownerTypes.contains result.spelling then return {operand := homes[stored.slot]!,kind := .place}
    let arms := env.alternatives result
    let logical ← (Array.range (env.width result)).mapM fun _ => slot
    let labels ← arms.mapM fun _ => fresh
    let fields ← stored.arms.mapM fun (_,types) => types.mapM fun t => localSlot ("?:" ++ t.spelling)
    let patterns := (stored.arms.zipIdx.toList.map fun ((tag,_),i) =>
      [tag] ++ fields[i]!.toList ++ ["->",labels[i]!]).intersperse ["|"]
    emit s (["match",homes[stored.slot]!] ++ patterns.flatten)
    for ((_,types),i) in arms.zipIdx do
      mark s labels[i]!
      writeWords s logical (#[toString i] ++ fields[i]!)
      for w in fields[i]! do emit s ["drop",w]
      guardFields s types (logical.extract 1 logical.size)
      jump s finish
    mark s finish
    return Value.ofOperands logical
  let arms := env.alternatives result
  let logical ← (Array.range (env.width result)).mapM fun _ => slot
  for (success,tag) in [(true,"Ok"),(false,"Err")] do
    let ordinal ← logicalTag s arms tag
    let edge := plan.edge success
    mark s (if success then yes else no)
    if let some win := span then emit s ["drop",win.child]
    let words := if let some v := edge.singleton then #[toString v] else edge.outputs.map fun i => homes[i]!
    writeWords s logical (#[toString ordinal] ++ words)
    for (f,i) in plan.formals.zipIdx do
      if f.ty != .word then continue
      let live := if success then f.ok else f.err
      if live then emit s ["drop",homes[i]!]
      if !f.entry then continue
      emit s ["set",homes[i]!,"0"]
    guardFields s arms[ordinal]!.2 (logical.extract 1 logical.size)
    jump s finish
  mark s finish
  return Value.ofOperands logical

def providerValue? (eval : Expr → Emit Value) (e : Expr) : Emit (Option Value) := do
  if let .call name args := e then
    let some p := (← read).providers[name.text]? | return none
    let owns := p.formals.zipIdx.any fun (f,i) => f.ty != .word && !f.ty.isBorrowed && !p.stored.any (·.slot == i)
    if owns then return none
    let some ty ← typeOf? e | problem name.toSite "S_TYPE" "missing provider result type"
    return some (← emitCall eval name.toSite args p ty)
  hostValue? eval e

def hostCapture? (eval : Expr → Emit Value) (st : Stmt) : Emit Bool := do
  let .capture n e := st | return false
  let some p ← hostPath? e | problem n.toSite "S_VIEW" "capture requires a host path"
  unless (p.type matches .host _ | .hostSlice _) && !p.steps.isEmpty do
    problem n.toSite "S_VIEW" "capture requires a record or slice field"
  let (handle,holds) ← readHost eval p
  clearHosts n.toSite (holds.extract 0 (holds.size-1))
  let parent ← refusal; let clean ← fresh; let go ← fresh
  jump n.toSite go; mark n.toSite clean; emit n.toSite ["clear",handle]; jump n.toSite parent; mark n.toSite go
  modify fun b => {b with ownerFailure := some clean, hostCaptures := b.hostCaptures.push handle}
  bind n {name := handle,kind := .place,type := some p.type,immutable := true}
  return true

end Vive.Surface.Lowering
