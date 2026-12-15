-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs
import Vive.Surface.Frame.ByteTable

/-! Constructor payloads follow declared field order. A moved place
    supplies its original slot until packing transfers custody. Other
    fields obtain their own typed slots before the next expression. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

def stageOperands (build : Read α) : Read α := do
  let enclosing := (← get).scope
  let since := (← get).lastClose
  let operands ← build
  retainLenders enclosing (operandLenders (← get) since)
  return operands

private def retainField (s : Site) (ty out : String) (onSuccess := false) : Read String := do
  let ctx ← read
  unless ctx.calls.canForget ctx.source.environment.shapes ty do
    register s ["drop",out] onSuccess
  return out

def lendTemporary (s : Site) (ty home : String) (dst : Option String) : Read String := do
  if dst.isNone then return home
  put s dst (← retainField s ty home true)

def zero (s : Site) (layout : Surface.Frame.ZeroShape) (dst : Option String := none) : Read String := do
  let out ← if let some name := dst then pure name else temporary layout.ty
  match layout with
  | .scalar _ .boolean => effect s "bool-set" [out,"false"]
  | .scalar _ .word => effect s "set" [out,"0"]
  | .scalar _ k =>
    let fp := ((← read).source.environment.shapes.floatSpelling? k).isSome
    effect s (if fp then "fp.from_bits" else "int.set") [out,"0"]
  | .factory _ ctor => effect s "call" [ctor,out] .propagate
  | .store _ kind => effect s (kind ++ ".init") [out,"0"] .propagate
  | .array _ elem => effect s "array.fill" [out,← zero s elem]
  | .freshArray ty child =>
    let cursor ← temporary ("array<" ++ ty ++ ",prefix>")
    let again ← label
    effect s "array.begin" [cursor]
    mark s again
    stageOperands do
      register s ["drop",cursor] false
      let item ← zero s child
      register s ["drop",item] false
      effect s "prefix.put" [cursor,item] .propagate
    effect s "array.close" [out,cursor] (.otherwise again)
  | .record _ members =>
    let fields ← stageOperands <| members.mapM fun child => do
      retainField s child.ty (← zero s child)
    effect s "pack" (out :: fields)
  return out
termination_by sizeOf layout

private def payload (arg : Input) (ty : String) (checked : Bool) : Read String := do
  if let some src := Surface.Frame.movedField? (← get).scope.names.place arg.term then return ← name src.text
  let out ← temporary ty
  discard <| arg.payload out checked
  retainField arg.term.site ty out

def arrayType (args : List Input) : Read String := do
  (operandHints (← read) (← get)).arrayType args

def recordItems (site : Site) (args : List Input) (ty : String) (record : Surface.Frame.NamedConstructor) :
    Read (String × List (Input × String)) := do
  let ctx ← read
  let s ← get
  let expand := fun fields defaults => do
    let target := Surface.Frame.constructorCall? defaults
    let args ← liftM (Input.grouped ctx.source.body.logical.inputGroups target args fields (·.1) (fun _ _ => ""))
    let args ← liftM (Input.constructorOperands site defaults fields args)
    if let some gap := args.find? (fun x => x.spelling == "..") then
      let field := Input.inferred (← syntaxContext) args gap target
      liftM (forwarded (Input.positional args) (fields.map fun f => field.get f.1 (fun _ => "") true) Input.spelling)
    else pure args
  record.prepare ty (operandHints ctx s) expand

private def byteTableRow (t : Term) : Read String := do
  let ty ← declaredType? t.term
  let some row := Surface.Frame.ByteTable.rowValue? t.term ty | t.toInput.word
  let dst ← temporary (← initialType "bytes" row)
  if let .window base .. := row then
    if !(t.term matches .window ..) then
      let source := if ty.map Core.Ty.referent matches some (.cell _) then
          selection base t (some (wordLiteral base.site 0))
        else t
      if let some w := (source.toInput.lendBuffer row).window? then return ← w.open row.site false (some dst)
  t.toInput.readAs (some dst)

def construct? (token : Surface.Token) (terms : List Term)
    (expected dst : Option String) (checked := false) : Read (Option String) := do
  let args := terms.map Term.toInput
  let site := token.toSite
  let key := token.text
  let expected := (← dst.mapM typeOf).join <|> expected
  let expected ← if key == "[]" && expected.isNone then some <$> arrayType args else pure expected
  let some (ty, layout) ← constructorType? token expected | do
    if Surface.Frame.contextualConstructor key then throw s!"unknown value constructor '{key}'"
    return none
  let (ty, tag, items) ← match layout with
    | .named record =>
      if record.tag.isSome && record.written?.isNone then
        let ctx ← read
        discard <| liftM (ctx.calls.checkCase ctx.source.body.logical.qualifier token (Surface.Frame.declaresLocal ctx.localCalls key))
      let (ty,items) ← recordItems site args ty record
      pure (ty,record.tag,items)
    | .elements count elem =>
      let n := count.getD args.length
      unless n > 0 ∧ args.length = n ∧ args.all (fun x => !Surface.Frame.rangeArgument x.term) do
        throw "expected one positional expression for each array element"
      let calls := (← read).calls
      let ty := if count.isSome then ty else calls.spelling (.array n elem)
      let field := calls.spelling elem
      pure (ty,none, args.map (·, field))
    | .byteTable =>
      let rows ← terms.mapM byteTableRow
      let home ← temporary
      effect site "set" [home,toString rows.length]
      let table ← dst.elim (temporary ty) pure
      effect site "slice.table" ([table,home] ++ rows)
      return some table
  let places ← stageOperands <| items.mapM fun (arg, element) =>
    if layout.positionResult arg.term then arg.readAs none else payload arg element checked
  let placesAt := (← get).scope.names.place
  let moves := items.any fun (arg,_) => (Surface.Frame.movedField? placesAt arg.term).isSome
  let target := layout.destination? ty expected dst moves
  let x ← target.elim (temporary ty) pure
  match tag with
  | none => effect site "pack" (x :: places)
  | some label => effect site "inject" (x :: SourceSlots.operandName label :: places)
  if layout matches .elements none _ then
    return some (← lendTemporary site ty x dst)
  let some out := dst | return some x
  if x != out then effect site "move" [x, out]
  return some out

end Vive.Compiler.Correspondence.Framed
