-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Sequences
import Vive.Compiler.Correspondence.Framed.Branches
import Vive.Compiler.Correspondence.Framed.Tuples

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

structure Publication where
  destination : String
  source : String
  moving : Bool

/-- Semantic writes happen in order after all the right-hand sides
    have been inspected. The move case consumes the saved resource. -/
def Publication.command (p : Publication) : Command :=
  if p.moving then .effect "move" [p.source, p.destination] .next
  else .effect "set" [p.destination, p.source] .next

private def publish (site : Site) (saved : List Publication) : Read Unit :=
  modify fun s =>
    let writes := saved.toArray.map (fun p => (site, p.command))
    {s with program := {s.program with commands := s.program.commands ++ writes}}

private def physical (site : Site) (ok : Bool) (items : List Output) : Read Unit := do
  let sig := (← read).source.signature
  let arm := if ok then sig.ok else sig.err
  let slots := arm.fields.filterMap fun raw =>
    if raw.startsWith "@" || raw.startsWith "%" then none else (raw.splitOn ":").head?
  let saved ← items.zipIdx.mapM fun (item, i) => do
    let some dst := item.target <|> slots[i]? | throw "missing exit place"
    match item.value with
    | .moved n =>
      let src ← name n
      let ty := ((← typeOf src) <|> sig.resultType dst).getD "word"
      let temp ← temporary ty
      effect site "move" [src, temp]
      return Publication.mk dst temp true
    | .scalar e =>
      let temp ← temporary
      let src ← value e (some temp)
      return Publication.mk dst src false
  publish site saved
  finish site ok

private def stageReturn (destinations : List String) (exprs : List Expr) : Read (List Publication) := do
  let mut saved := #[]
  let mut reads := #[]
  let mut later := exprs.countP mayWrite
  for (dst, e) in destinations.zip exprs do
    if mayWrite e then later := later - 1
    let ty := (← typeOf dst).getD "word"
    if let .name token := e then
      if (← name token.text) == dst then
        let held ← hold e dst (later > 0)
        reads := reads.push held
        if held.saved != dst then saved := saved.push (Publication.mk dst held.saved (ty != "word"))
        continue
    if destinations.length == 1 || Surface.Frame.isBorrowedPlace (ty.splitOn "@").head! then
      discard <| value e (some dst)
    else
      let temp ← temporary (Surface.Frame.callPlaceType ty id)
      let src ← value e (some temp)
      saved := saved.push (Publication.mk dst src (ty != "word"))
  consumes reads.toList
  return saved.toList

private def logicalExit (site : Site) (ok : Bool) (exprs : List Expr) : Read Unit := do
  let some exits := (← read).source.body.logical | throw "expected logical return"
  if exprs.isEmpty then return ← finish site ok
  let destinations := if ok then exits.success else exits.failure
  if destinations.length != 1 then
    if let [e] := exprs then
      if ← applyCall? e (some (destinations.map Destination.place)) then return ← finish site ok
  unless destinations.length = exprs.length do throw "result arity on a logical exit"
  if destinations.length > 1 then
    if let some actual ← Tuple.propose destinations exprs then
      for (dst, src) in destinations.zip actual.val do
        if dst != src then effect site "set" [dst, src]
      return ← finish site ok
  publish site (← stageReturn destinations exprs)
  finish site ok

private def localPlace (x : Local) : Read Unit := do
  let ctx ← read
  if let some e := x.initial then
    if ctx.source.body.logical.isSome && x.ty?.isNone && !ctx.source.defaults.named.contains x.token.text then
      if ← applyCall? e (some [.binding x.token.text true]) then return
  let ty := x.ty?.map ctx.calls.nominals.resolve <|> ctx.source.defaults.lookup x.token.text
  let ty ← match ty, x.initial with
    | some t, _ => pure t
    | none, some e => typeFor e
    | _, _ => pure "word"
  let dst ← introduce x.token.text ty
  if let some e := x.initial then discard <| value e (some dst)

private def write (site : Site) (target e : Expr) : Read Unit := do
  let target := match target with | .propagate _ inner => inner | _ => target
  match target with
  | .index (.call t #[order]) _ offset =>
    let endian ← hold order (← word order) (mayWrite offset || mayWrite e)
    let (i, v) ← pair offset e
    consumes [endian]
    packed site t.text endian.saved fun base fmt =>
      effect site "bytes.write" [base, i, fmt, v] .propagate
  | .index base _ offset =>
    if ← replaceCell? site base (term offset).toInput (term e).toInput then return
    let (root, fields) ← address base
    let (i, v) ← pair offset e
    match fields with
    | [] => effect site ((← carrier root) ++ ".store") [root, i, v] .propagate
    | [fmt] => effect site "bytes.write" [root, i, fmt, v] .propagate
    | _ => throw "nested indexed write"
  | .field .. =>
    let (root, fields) ← address target
    discard <| value e (some (".".intercalate (root :: fields)))
  | _ => throw "unsupported assignment target"

private def tuple (names : List Surface.Token) (es : List Expr) : Read Unit := do
  if let [e] := es then
    if ← applyCall? e (some (names.map fun n => .binding n.text false)) then return
  unless names.length = es.length do throw "tuple assignment arity"
  let places ← names.mapM (fun n => name n.text)
  let staged ← match ← Tuple.propose places es with
    | some sources => pure sources.val
    | none => (places.zip es).mapM fun (n, e) => do
      let ty := (← typeOf n).getD "word"
      value e (some (← temporary ty))
  for (n, src) in names.zip staged do
    let dst ← ensure n.text "word"
    let ty := (← typeOf dst).getD "word"
    if (← fixed ty) || (← floating ty) then
      effect n.toSite "dup" [dst, src]
      effect n.toSite "clear" [src]
    else effect n.toSite "set" [dst, src]

private def chain (names : List Surface.Token) (v : Expr) : Read Unit := do
  let slots ← names.reverse.mapM (fun n => ensure n.text "word")
  let simple := v matches .name _ | .literal .. | .boolean ..
  let rhs ← if simple then word v else do value v (some (← temporary))
  for (n, dst) in names.reverse.zip slots do effect n.toSite "set" [dst, rhs]

def Statement.act (stmt : Statement) (site : Site) : Read Unit := do
  match stmt with
  | .locals xs => xs.forM localPlace
  | .tuple names es => Framed.tuple names es
  | .chain names e => Framed.chain names e
  | .write target e => Framed.write site target e
  | .assign token fresh e =>
    if (← read).source.body.logical.isSome then
      if ← applyCall? e (some [.binding token.text fresh]) then return
    let declared ← if fresh then pure none else typeOf token.text
    let ty ← match declared with | some t => pure t | none => typeFor e
    let dst ← if fresh then introduce token.text ty else ensure token.text ty
    discard <| value e (some dst)
  | .exit ok xs => physical site ok xs
  | .returnValues ok es => logicalExit site ok es
  | .fields base start items => Framed.fields base start items
  | .join left right outcomes => joined site left right outcomes
  | .invoke e =>
    unless ← applyCall? e none do throw "expected a logical invocation"
  | .operation op suffix => routed site suffix (perform site op)
  | .guard conditions suffix => guardList conditions suffix
  | .goto dest => Framed.goto site dest
  | .cleanup op places =>
    for n in places do effect site op [← name n]
  | .transfer quit =>
    let some (stop, next) := (← get).scope.loop | throw "control transfer outside a loop"
    Framed.goto site (if quit then stop else next)

private def marked : Expr → Bool
  | .unary t _ => ["edit", "move", "&"].contains t.text
  | _ => false

private def valueCall? (ctx : SyntaxContext) (words : Phrase) (op : Operation) (suffix : Suffix) :
    Read (Option Expr) := do
  let c ← read
  if !ctx.logical || !(op.policy matches .infer) || op.windows?.isSome then return none
  unless suffix matches .edge .next | .edge .propagate do return none
  let target := resolveTarget c op.target
  let some sig := c.calls.find? (Source.Targets.name target) | return none
  if op.operands.contains ".." then
    let .ok e := words.read ctx Surface.expression | return none
    let some (_, args) := invocation e | return none
    return if args.any marked then some e else none
  let physical := (suffix matches .edge .propagate) && op.operands.length == sig.frame.entry.length &&
    sig.frame.formals.any (!·.live)
  if physical then return none
  return some (← liftM (words.read ctx Surface.expression))

def atom (words : Phrase) : Read Unit := do
  let ctx ← syntaxContext
  let some first := words.head? | throw "empty statement"
  let stmt ← liftM (Statement.parse ctx words)
  if let .operation op suffix := stmt then
    if let some e ← valueCall? ctx words op suffix then
      if ← applyCall? e none then return
  stmt.act first.val.toSite

end Vive.Compiler.Correspondence.Framed
