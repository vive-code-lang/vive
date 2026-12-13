-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Forms
import Vive.Compiler.Correspondence.Framed.Branches
import Vive.Surface.Frame.PlaceBinding

/-! A range reads its bounds left to right. A continue advances the
    private cursor unless it has reached an inclusive endpoint. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site Token Parse)

inductive Item where
  | index
  | view (op base : String)
  | indexed (hidden : Bool) (selectItem : String → String → Read Unit)
  | table (name offsets row value : String) (publish : Read Unit)

structure Extent where
  first : String
  stop : String
  item : Item

private def endpoints (lo hi : Expr) : Read Extent := do
  let first ← word lo
  let stop ← temporary
  let held ← holdBefore lo first hi
  discard <| valueInto hi stop
  consumes [held]
  return ⟨held.saved, stop, .index⟩

private def view (site : Site) (src : Expr) : Read Extent := do
  let base ← word src
  let kind ← carrier base
  let stop ← temporary
  effect site (kind ++ ".len") [stop, base]
  return ⟨"0", stop, .view kind base⟩

private def table (site : Site) (r : RangeSource) (key : String) (index : Expr) : Read Extent := do
  let some (.rows offsets) := (← read).source.environment.tables[key]? | throw "missing row offsets"
  let row ← word index
  let first ← temporary
  let stop ← temporary
  let ordinal ← r.inputs.ordinal.mapM fun n => do
    let pos ← temporary
    effect site "set" [pos,"0"]
    return (← introduce n.text "word",pos)
  effect site "set" [first, row]
  effect site "call" [offsets, first] .propagate
  effect site "add" [stop, row, "1"]
  effect site "call" [offsets, stop] .propagate
  let name := r.inputs.first.item.text
  let assigned := r.inputs.first.mode == .assign
  let value ← if assigned then temporary else introduce name "word"
  let publish := do
    if let some (dst,pos) := ordinal then
      effect site "set" [dst,pos]
      effect site "add" [pos,pos,"1"]
    if assigned then discard <| valueInto (.name (site.token value)) (← writablePlace name)
  return ⟨first, stop, .table key offsets row value publish⟩

private inductive Items where
  | view (src : Expr)
  | indexed (site : Site) (length : Expr) (select : Bool → String → String → Read Unit)

private def items (ordinal : Option Token) (item : Surface.Frame.Logical.ItemBinder)
    (source : Expr) (required : Bool) : Read Items := do
  let (loan,src) := match source with
    | .unary op src => if op.text == "&" then (some op,src) else (none,source)
    | _ => (none,source)
  let src ← resultOperand src
  let cut ← if loan.isNone && Surface.Frame.clipped src then
    pure (((← read).calls.storageType? (← typeFor src)).any Core.Ty.isByteView)
  else pure false
  let src ← if cut then pure (.name (src.site.token (← word src))) else pure src
  let ty ← match components src with
    | some path => nameType (".".intercalate path)
    | none => pure none
  let packed ← indexedBytes? src
  if item.mode == .fresh && ordinal.isNone && !required && loan.isNone && packed.isNone &&
      (ty.bind (← read).source.environment.shapes.indexed?).isNone then
    return .view src
  let s := src.site
  let length := Expr.field src (s.token "len")
  let width := (packed.bind (·.2.packedFormat?)).elim 1 (·.layout.bytes)
  let selectItem := fun independent visible counter => do
    if item.mode == .place then
      if loan.isSome then throw "expected an indexed place for a place binder"
      let some (root :: fields) := (components src).orElse (fun _ =>
          src.namedSelector?.map fun (root,fields) => root.text :: fields)
        | throw "expected a named collection"
      let b := Surface.Frame.PlaceBinding.element (s.token root) fields item.item
      return ← bindPlaceNames b [.saved counter]
    let i := Expr.name (ordinal.getD {item.item with text := visible})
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
  return .indexed s length selectItem

private def RangeSource.bounds (r : RangeSource) (site : Site) : Read Extent := do
  let {ordinal,first,source,companions,extent} := r.inputs
  if let .interval hi _ := extent then return ← endpoints source hi
  let bounds := extent.bounds?
  if let .index (.field (.name t) field) _ row := source then
    if bounds.isNone && field.text == "rows" && (← nameType t.text).isNone then
      return ← Framed.table site r t.text row
  match ← items ordinal first source (bounds.isSome || !companions.isEmpty) with
  | .view src => view site src
  | .indexed startOf length readFirst =>
    let (start,stop) := bounds.getD (.literalAt startOf 0,length)
    let loop ← endpoints start stop
    let mut reads := #[readFirst]
    for (item,src) in companions do
      let .indexed _ len select ← items ordinal item src true | throw "missing companion collection"
      if bounds.isNone then effect len.site "eq" [loop.stop, ← word len] .propagate
      reads := reads.push select
    let readItems := fun visible counter => do
      for select in reads do select bounds.isSome visible counter
    return {loop with item := .indexed ordinal.isNone readItems}

private def Item.deliver (item : Item) (site : Site) (dst index : String) : Read Unit := do
  match item with
  | .index => effect site "set" [dst, index]
  | .indexed hidden selectItem =>
    if !hidden then effect site "set" [dst, index]
    selectItem dst index
  | .view op base => effect site (op ++ ".load") [dst, base, index] .propagate
  | .table key _ _ _ publish =>
    effect site "set" [dst, index]
    effect site "call" [key, dst] .propagate
    publish

def iteration (step done_ : String) (body : Read Unit) : Read Unit := scopedBody do
  modify fun s => {s with scope := {s.scope with loop := some (done_, step, markOf s.scope.closing)}}
  body

private def Extent.describe (e : Extent) (binder : Token) (visible i test deliver step done_ : String) :
    Surface.Frame.CountLoop :=
  {binder, index := i, test, advance := step, stop := done_, limit := e.stop
   first := match e.item with | .table _ _ row .. => row | _ => e.first
   body := some deliver
   tables := match e.item with | .table key offsets .. => some (offsets, key) | _ => none
   item := match e.item with
     | .indexed true _ => none
     | .index | .indexed .. | .table .. => some (.index visible)
     | .view "bytes" base => some (.byte visible base)
     | .view _ base => some (.word visible base)}

def each (site : Site) (header : Phrase) (body : RangeSource → Read Unit) : Read Unit := do
  let parser ← syntaxContext
  match h : rangeHead parser header with
  | .error reason => throw reason
  | .ok (binder, source) =>
    nested do
      let extent ← source.bounds site
      let hidden := extent.item matches .indexed true _
      let visible ← match extent.item with
        | .indexed true _ => temporary
        | .table _ _ _ value _ => pure value
        | _ => introduce binder.text "word"
      let i ← if hidden then pure visible else if extent.item matches .table .. then pure extent.first else temporary
      let test ← label
      let deliver ← label
      let step ← label
      let exit_ ← label
      let inclusive := source.inputs.extent.inclusive
      let count := {extent.describe binder visible i test deliver step exit_ with inclusive}
      let origin := RangeSite.mk header parser source count h
      modify fun s => {s with program := {s.program with ranges := s.program.ranges.push origin}}
      if extent.first != i then effect site "set" [i, extent.first]
      mark site test
      effect site (if inclusive then "le" else "lt") [i, extent.stop] (.branch deliver exit_)
      mark site deliver
      extent.item.deliver site visible i
      iteration step exit_ (body source)
      mark site step
      if inclusive then effect site "lt" [i, extent.stop] (.otherwise exit_)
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
  iteration test done_ body
  mark site test
  after
  mark site done_

end Vive.Compiler.Correspondence.Framed
