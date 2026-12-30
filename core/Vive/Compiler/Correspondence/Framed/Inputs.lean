-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WindowBounds
import Vive.Surface.Frame.Conditions

/-! Readers for a supplied operand, its expected type and its window. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)
open Surface.Frame (Callable clipped)

structure WindowRead where
  parent : Expr
  receiver : Read SequencePlace
  start : Expr
  readStart : Read String
  count : Expr
  readCount : Read String
  acquire : Option Surface.Site → Read String
  indexReads : Array (Read String) := #[]

def WindowRead.fromSlot (x : WindowRead) (src : String) : WindowRead :=
  {x with parent := .name (x.parent.site.token src), receiver := pure ⟨src,[]⟩}

def WindowRead.prepared (x : WindowRead) (edit : Option Surface.Site) : Read WindowRead := do
  return x.fromSlot (← x.acquire edit)

def WindowRead.cutSource (x : WindowRead) (edit : Bool) (target : Option String := none) : Read WindowRead := do
  unless clipped x.parent || (← heldDescriptor? x.parent).isSome do return x
  let writable := edit || (target.bind (← read).calls.storageType?).any Core.Ty.isExclusiveView
  x.prepared (if writable then some x.parent.site else none)

def Windows.limit (parent : Expr) (resident : String) (count : Expr) (readCount : Read String) :=
  if count.windowEnd?.getD count matches .name {text := "..", ..} then
    let site := count.site
    let base := if (components parent).isSome then parent else .name (site.token resident)
    projection (.field base (site.token "len")) none
  else readCount

def WindowRead.evaluate (x : WindowRead) (later : Bool) (saved : Windows.Saved) (stride? : Option Nat := none)
    (extent? : Option (Read String) := none) (endpoint := false) : Read (String × Grant × Windows.Saved) := do
  let root ← x.receiver
  let stride ← stride?.elim (do
    let ty := (← typeOf root.name).bind (← read).calls.storageType?
    pure ((ty.bind Core.Ty.packedFormat?).elim 1 (·.layout.bytes))) pure
  let width := extent?.getD (Windows.limit x.parent root.name x.count x.readCount)
  let (cut,saved) ← Windows.readCut ⟨x.start,later || mayWrite x.count⟩ ⟨x.count,later⟩ x.readStart width stride saved endpoint
  let grant := if endpoint then
      {indices := root.indices,endpoints? := some (cut.val.extent,Surface.Frame.ChildLimit.select x.count endpoint later)}
    else cut.val.grant root.indices
  return (root.name,grant,saved)

def projectMember (site : Surface.Site) (dst root index : String) (fields : List String) : Read Unit :=
  effect site "view.project" ([dst,root,index] ++ fields) .propagate

def WindowRead.entire (x : WindowRead) := Windows.entire x.start x.count

/-- Each complete projection checks the current row before the next
    coordinate is read. The last descriptor stays live for its consumer. -/
def Selected.lend (p : Selected) (site : Surface.Site) (indices : Array (Read String)) (elem : Core.Ty)
    (edit : Bool) (dst hint : Option String) : Read String := do
  let calls := (← read).calls
  let ty := Surface.Frame.Callables.projectedType elem edit (hint.bind calls.storageType?)
  let write := ty.isExclusiveView
  if write then request p.root .edit
  let out ← result dst (calls.spelling ty)
  let mut root := p.root
  for (step,i) in p.steps.zipIdx do
    let some action := indices[i]? | throw "missing projected coordinate"
    let pos ← action
    let child ← match p.steps[i+1]? with
      | none => pure out
      | some next => temporary ((if write then "mutview<" else "view<") ++ next.element ++ ">")
    projectMember site child root pos step.fields
    root := child
  return out

def childSlice (site : Surface.Site) (src elem : String) (dst : Option String := none) : Read String := do
  let whole ← result dst ("slice<" ++ elem ++ ">")
  effect site "slice.view" [whole,src] .propagate
  return whole

def WindowRead.open (window : WindowRead) (site : Surface.Site) (edit : Bool) (dst : Option String)
    (layout : Option Core.Ty := none) : Read String := do
  let target ← dst.elim (pure none) typeOf
  let mut window := window
  if let some (p,elem) ← arrayField? window.parent then
    let lend := p.lend site window.indexReads elem edit
    if window.entire then return ← lend dst target
    window := window.fromSlot (← lend none target)
  window ← window.cutSource edit target
  let from_ ← typeFor window.parent
  let calls := (← read).calls
  let some source := calls.storageType? from_ | throw "expected a contiguous sequence"
  let requested := target.bind calls.storageType?
  let some (op,kind) := Surface.Frame.Callables.typedWindow? source edit requested layout | throw "expected a contiguous sequence"
  let ty := calls.spelling kind
  let selected ← byteProjection? window.parent
  let w ← match selected with
    | some (root,_) => do
      let (name,fields) ← address root
      pure {window with receiver := pure ⟨".".intercalate (name::fields),[]⟩}
    | none => pure window
  let w ← if kind.isExclusiveView then do
    let src ← w.receiver
    request src.name .edit
    pure {w with receiver := pure src}
  else pure w
  let child := (← declaredType? w.parent).bind Core.ExclusiveSlices.element?
  if let some elem := child then
    if op == "slice.open" && w.entire then
      return ← childSlice site (← w.receiver).name elem.spelling (some (← result dst ty))
  let stride := kind.packedFormat?.elim 1 (·.layout.bytes)
  -- A complete group path names an independent input slot.
  let groups := (← read).source.body.logical.inputGroups
  let member? := if groups.members.isEmpty then none else
    (components w.parent).bind fun path => groups.members[".".intercalate path]?
  let parent := member?.elim w.parent fun slot => .name (w.parent.site.token slot)
  if Surface.Frame.Callables.wholeCut parent w.start w.count source (requested.getD kind) stride then
    if parent matches .field .. then return ← projection parent (some (← result dst ty))
    let src := (← w.receiver).name
    let out ← result dst ty
    effect site "borrow.place" [out,src]
    return out
  let (src,grant,saved) ← w.evaluate false {} stride
  let some (first,count) := grant.extent? | throw "missing window bounds"
  consumes saved.reads.toList
  let out ← result dst ty
  let src ← child.elim (pure src) fun elem => childSlice site src elem.spelling
  if selected.isSome || layout.isSome then
    if let some raw := calls.rawBridge? (← nameType src) (requested.getD kind) then
      let cut ← temporary raw.spelling
      openRange site op cut src first.saved count.saved
      openRange site "bytes.window" out cut "0" count.saved
      return out
  openRange site op out src first.saved count.saved
  return out

/-- Reading a computed selection places the producer at the evaluation
    point of this operand. The remainder only needs its slot name. -/
structure ResultPath (α : Type) where
  /-- Carry an edit request through the selectors to the window root. -/
  acquire : Bool → Read (Option String)
  select : String → α
  parentType : Read String

def ResultPath.map (p : ResultPath α) (f : α → β) : ResultPath β :=
  ⟨p.acquire, f ∘ p.select, p.parentType⟩

def ResultPath.prepare? (p : ResultPath α) (edit := false) : Read (Option α) := do
  return (← p.acquire edit).map p.select

structure Input where
  term : Expr
  eval : Option String → Read String
  /-- Use the receiving slot or its expected type for contextual reads. -/
  produce? : Option (Option String → Option String → Read String) := none
  sequence? : Option (Read (Option SequencePlace)) := none
  window? : Option WindowRead := none
  indexReads : Array (Read String) := #[]
  hint? : Option (Bool → Read String) := none
  resultPath? : Option (ResultPath Input) := none
  borrowed? : Option Input := none
  /-- A forwarded range reads each index in the scope that supplied it. -/
  readPath? : Option (Surface.Frame.Callables → Expr → Input) := none
  /-- Look up an inner operand in the same fold that captured its type reader. -/
  nestedHint? : Expr → Option (Read String) := fun _ => none

def Input.typeHint (x : Input) (producer := false) : Read String :=
  x.hint?.elim (typeFor x.term) (· producer)

def Input.initialHint (x : Input) (projecting := false) : Read String := do
  if (← (operandContext (← read) (← get)).unresolved? [x.term]).isSome then
    throw "anonymous constructor needs an expected type"
  x.typeHint projecting

def Input.hintAt? (x : Input) (e : Expr) : Option (Read String) :=
  if x.term == e then some (x.typeHint true) else x.nestedHint? e

def PlaceScope.operandHints (scope : PlaceScope) (ctx : Context) (places : Std.HashSet String)
    (aliases : Surface.NamedPlaces) (args : List Input) : Surface.Frame.OperandHints Read Input :=
  let hint e := (args.findSome? (·.hintAt? e)).getD (typeFor e)
  ⟨{scope.operandContext ctx places aliases with valueType? := some hint},Input.term,(·.typeHint true)⟩

def operandHints (ctx : Context) (s : Environment) (args : List Input) :=
  PlaceScope.operandHints ⟨s.scope.names,s.types,ctx.source.environment.shapes⟩ ctx s.scope.declared s.scope.fieldNames args

def Input.prepare? (x : Input) : Read (Option Input) :=
  x.resultPath?.bindM fun p => p.prepare?

def Input.prepared (x : Input) : Read Input := do return (← x.prepare?).getD x

def Input.spelling (arg : Input) := argumentName arg.term

def Input.positional (given : List Input) :=
  given.filter (fun arg => (Surface.Frame.namedArgument? arg.term).isNone)

def namedSequence (path : List String) : Read (Option SequencePlace) := do
  let key ← name (".".intercalate path)
  return if (← typeOf key).any (← read).calls.viewStorage then some ⟨key,[]⟩ else none

/-- Recover a contextual cast from the authored read and its receiving type. -/
def Input.readAs (x : Input) (dst : Option String) (expected : Option String := none) : Read String := do
  let x ← x.prepared
  if dst.isNone && (Surface.Frame.decimalAtom? x.term).isSome then
    if let some ty := expected.bind (← read).source.environment.shapes.floatName? then
      return ← x.eval (some (← temporary ty))
  if dst.isNone && Surface.Frame.predicateSyntax x.term then
    if let some ty := expected then
      if ((← read).source.environment.shapes.predicateForm? ty).isSome then
        return ← x.eval (some (← temporary ty))
  if Surface.Frame.scalarPlaceRead x.term then
    if let some ty ← receivingType dst expected then
      let shapes := (← read).source.environment.shapes
      if (shapes.scalar? ty).isSome then
        let r := shapes.integerRead (← read).calls.storageType? (some (← x.typeHint)) (some ty)
        if r.implicit then
          let out ← result dst ty
          let src ← match x.term with
            | .unary {text := "&", ..} (.name n) => name n.text
            | _ => x.eval none
          readInteger x.term.site out src r
          return out
  if let some app := x.produce? then return ← app (if dst.isNone then expected else none) dst
  x.eval dst

def Input.numberType (x : Input) : Read String := do
  if let some ty := Surface.Frame.integerDefault? x.term then return ty
  numberHint (x.typeHint true)

def Input.numberInput (x : Input) (promoteBool := true)
    (expected : Option String := none) : Read String := do
  let src ← if expected.isSome then x.readAs none expected
    else if Surface.Frame.needsNumberSlot x.term then
      let ty ← x.numberType
      if (← read).source.environment.shapes.isScalar ty then x.readAs (some (← temporary ty))
      else x.eval none
    else x.eval none
  let some ty ← typeOf src | return src
  if ty == "word" then return src
  let ctx ← read
  let shapes := ctx.source.environment.shapes
  if let some elem := (ctx.calls.storageType? ty).bind shapes.scalarReferent? then
    let out ← temporary elem
    effect x.term.site "dup" [out,src]
    return ← if promoteBool && shapes.boolean elem then boolWord x.term.site out else pure out
  if promoteBool && shapes.boolean ty then boolWord x.term.site src else pure src

def Input.convertInteger (arg : Input) (site : Surface.Site) (ty : String)
    (dst expected : Option String) : Read String := do
  unless ← (operandHints (← read) (← get) [arg]).toOperandContext.checkedPayload ty arg.term do
    return ← receiveNumber site ty dst expected fun out => discard (arg.readAs (some out))
  if arg.term matches .name .. | .field .. | .index .. then
    if (← arg.typeHint) == ty then return ← arg.readAs dst expected
  let hint := if (arg.term matches .call ..) && !Surface.Frame.predicateSyntax arg.term then some ty else none
  let src ← arg.numberInput false hint
  if dst.isNone && expected.getD ty == ty && (← typeOf src) == some ty then return src
  receiveNumber site ty dst expected fun out => castInto site out src

end Vive.Compiler.Correspondence.Framed
