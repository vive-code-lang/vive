-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Forms
import Vive.Compiler.Correspondence.Framed.Branches
import Vive.Surface.Frame.PlaceBinding

/-! A range reads its bounds left to right. A continue advances the
    private cursor unless it has reached an inclusive endpoint. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site Token Parse)

private abbrev Extent := Surface.Frame.RangeSeed (Read Unit)

private def endpoints (lo hi : Expr) : Read (String × String) := do
  let first ← inputSlot (word lo) (mayWrite hi)
  let stop ← temporary
  let held ← holdBefore lo first hi
  discard <| valueInto hi stop
  consumes [held]
  return (held.saved, stop)

private def view (site : Site) (binder : Token) (src : Expr) : Read Extent := do
  let base ← word src
  let kind ← carrier base
  let stop ← temporary
  effect site (kind ++ ".len") [stop, base]
  let dst ← introduce binder.text "word"
  let i ← temporary
  let item := if kind == "bytes" then Surface.Frame.RangeItem.byte dst base else .word dst base
  return ⟨"0",stop,i,some item,effect site (kind ++ ".load") [dst,base,i] .propagate,none⟩

private inductive Items where
  | direct (seed : Extent)
  | indexed (length : Expr) (select : Bool → String → Read Unit)

private def table (site : Site) (ordinal : Option Token) (item : Surface.Frame.Logical.ItemBinder)
    (payload : Surface.Frame.TableRead) (key : Expr) (indexed : Bool) : Read Items := do
  let .rows offsets := payload.kind | throw "missing row offsets"
  let row ← word key
  let first ← temporary
  let stop ← temporary
  let index ← (if indexed then none else ordinal).mapM fun n => do
    let pos ← temporary
    effect site "set" [pos,"0"]
    return (← introduce n.text "word",pos)
  effect site "set" [first, row]
  effect site "call" [offsets, first] .propagate
  effect site "add" [stop, row, "1"]
  effect site "call" [offsets, stop] .propagate
  let name := item.item.text
  let assigned := item.mode == .assign
  let target := if assigned then temporary else introduce name "word"
  let publish := fun value => do
    effect site "call" [payload.target.text, value] .propagate
    if let some (dst,pos) := index then
      effect site "set" [dst,pos]
      effect site "add" [pos,pos,"1"]
    if assigned then discard <| valueInto (.name (site.token value)) (← writablePlace name)
  if indexed then
    effect site "sub" [stop,stop,first]
    return .indexed (.name (site.token stop)) fun independent i => do
      if independent then effect site "lt" [i,stop] .propagate
      let dst ← target
      effect site "add" [dst,first,i]
      publish dst
  let value ← target
  let readItem := do effect site "set" [value,first]; publish value
  return .direct ⟨row,stop,first,some (.index value),readItem,some (offsets,payload.target.text)⟩

private def items (site : Site) (ordinal : Option Token) (item : Surface.Frame.Logical.ItemBinder)
    (source : Expr) (required : Bool) : Read Items := do
  if let .index (.field base field) _ row := source then
    if field.text == "rows" then
      if let some payload ← indexedTable? base then return ← Framed.table site ordinal item payload row required
  let (loan,src) := match source with
    | .unary op src => if op.text == "&" then (some op,src) else (none,source)
    | _ => (none,source)
  let src ← resultOperand src
  let receiver := match src with | .unary {text := "edit",..} e => e | _ => src
  let src ← if Surface.Frame.clipped receiver then pure (.name (src.site.token (← word src))) else pure src
  let ty ← match components src with
    | some path => nameType (".".intercalate path)
    | none => pure none
  let packed ← indexedBytes? src
  if item.mode == .fresh && ordinal.isNone && !required && loan.isNone && packed.isNone &&
      (ty.bind (← read).source.environment.shapes.indexed?).isNone then
    return .direct (← view site item.item src)
  let s := src.site
  let length := Expr.field src (s.token "len")
  let width := (packed.bind (·.2.packedFormat?)).elim 1 (·.layout.bytes)
  let selectItem := fun independent counter => do
    if item.mode == .place then
      if loan.isSome then throw "expected an indexed place for a place binder"
      let some (root :: fields) := (components src).orElse (fun _ =>
          src.namedSelector?.map fun (root,fields) => root.text :: fields)
        | throw "expected a named collection"
      let b := Surface.Frame.PlaceBinding.element (s.token root) src fields.length item.item
      return ← bindPlaceNames b [.saved counter]
    let i := Expr.name (ordinal.getD {item.item with text := counter})
    let at_ := fun key =>
      let cell := Expr.index src s key
      loan.elim cell fun op => Expr.unary op cell
    let key := item.item.text
    let target ← if item.mode == .assign then writablePlace key
      else introduce key (← typeFor (at_ i))
    -- Only a full traversal proves i * width fits by testing i < byteLength / width.
    let key := if width == 1 || independent then i
      else (Expr.binary (s.token "*%") i (.literalAt s width)).atByte
    discard <| valueInto (at_ key) target
  return .indexed length selectItem

private def RangeSource.bounds (r : RangeSource) (site : Site) : Read Extent := do
  let {ordinal,first,source,companions,extent} := r.inputs
  if let .interval hi _ := extent then
    let (start,stop) ← endpoints source hi
    let dst ← introduce first.item.text "word"
    let i ← temporary
    return ⟨start,stop,i,some (.index dst),effect site "set" [dst,i],none⟩
  let bounds := extent.bounds?
  match ← items site ordinal first source (bounds.isSome || !companions.isEmpty) with
  | .direct seed => return seed
  | .indexed length readFirst =>
    let (start,stop) := bounds.getD (.literalAt source.site 0,length)
    let whole ← if bounds.isNone then some <$> endpoints start stop else pure none
    let mut reads := #[readFirst]
    for (item,src) in companions do
      let .indexed len select ← items site ordinal item src true | throw "missing companion collection"
      if let some (_,hi) := whole then effect len.site "eq" [hi, ← word len] .propagate
      reads := reads.push select
    let (lo,hi) ← whole.elim (endpoints start stop) pure
    let dst ← ordinal.mapM (fun n => introduce n.text "word")
    let i ← temporary
    let readItems := do
      if let some visible := dst then effect site "set" [visible,i]
      for select in reads do select bounds.isSome i
    return ⟨lo,hi,i,dst.map Surface.Frame.RangeItem.index,readItems,none⟩

/-- Tests run in the enclosing scope. Only the repeated block introduces a lexical scope. -/
def iteration (step done_ : String) (body : Read Unit) : Read Unit := do
  let outer := (← get).scope.loop
  modify fun s => {s with scope := {s.scope with loop := some (done_, step, markOf s.scope.closing)}}
  body
  modify fun s => {s with scope := {s.scope with loop := outer}}

def each (site : Site) (header : Phrase) (body : RangeSource → Read Unit) : Read Unit := do
  let parser ← syntaxContext
  match h : rangeHead parser header with
  | .error reason => throw reason
  | .ok (binder, source) =>
    nested do
      let extent ← source.bounds site
      let i := extent.cursor
      let test ← label
      let deliver ← label
      let step ← label
      let exit_ ← label
      let inclusive := source.inputs.extent.inclusive
      let count := extent.describe binder inclusive test deliver step exit_
      let origin := RangeSite.mk header parser source count h
      modify fun s => {s with program := {s.program with ranges := s.program.ranges.push origin}}
      if extent.tables.isNone then effect site "set" [i, extent.first]
      mark site test
      effect site (if inclusive then "le" else "lt") [i, extent.limit] (.branch deliver exit_)
      mark site deliver
      extent.deliver
      iteration step exit_ (scopedBody (body source))
      mark site step
      if inclusive then effect site "lt" [i, extent.limit] (.otherwise exit_)
      effect site "add" [i, i, "1"]
      goto site test
      mark site exit_

def repeatBody (site : Site) (ending : Repetition) (body : Read Unit) : Read Unit := do
  let begin ← label
  let test ← label
  let done_ ← label
  let after ← match ending with
    | .post words => pure (iteration test done_ (condition words done_ begin))
    | .times words => do
      let count ← liftM (words.read (← syntaxContext) Surface.Frame.valueExpression)
      let remaining ← temporary
      discard <| valueInto count remaining
      effect site "lt" ["0", remaining] (.otherwise done_)
      pure (do
        effect site "sub" [remaining, remaining, "1"]
        effect site "eq" [remaining, "0"] (.branch done_ begin))
  mark site begin
  iteration test done_ (scopedBody body)
  mark site test
  after
  mark site done_

end Vive.Compiler.Correspondence.Framed
