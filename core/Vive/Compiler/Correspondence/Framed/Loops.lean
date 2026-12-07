-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Forms
import Vive.Compiler.Correspondence.Framed.Branches

/-! A half-open range reads the first endpoint before evaluating the
    second. Its visible binder is a fresh lexical place. A continue
    advances the private cursor, and a break leaves the loop. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site Token Parse)

inductive Item where
  | index
  | view (op base : String)
  | indexed (hidden : Bool) (selectItem : String → String → Read Unit)
  | table (name offsets row : String)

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

private def table (site : Site) (key : String) (index : Expr) : Read Extent := do
  let some (.rows offsets) := (← read).source.environment.tables[key]? | throw "missing row offsets"
  let row ← word index
  let first ← temporary
  let stop ← temporary
  effect site "set" [first, row]
  effect site "call" [offsets, first] .propagate
  effect site "add" [stop, row, "1"]
  effect site "call" [offsets, stop] .propagate
  return ⟨first, stop, .table key offsets row⟩

private def collection (site : Site) (binder : Token) (second : Option Token)
    (r : CollectionRange) : Read Extent := do
  let (loan,src) := match r.source with
    | .unary op src => if op.text == "&" then (some op,src) else (none,r.source)
    | _ => (none,r.source)
  let src ← resultOperand src
  let cut ← if loan.isNone && Surface.Frame.clipped src then
    pure (((← read).calls.storageType? (← typeFor src)).any Core.Ty.isByteView)
  else pure false
  let src ← if cut then pure (.name (src.site.token (← word src))) else pure src
  let src ← packedCells src
  let ty ← match components src with
    | some path => nameType (".".intercalate path)
    | none => pure none
  let packed ← match src,ty with
    | .field root field, none => do
      let raw := if (← cellFormat? root).isSome then Expr.field root (root.site.token "bytes") else root
      pure ((Surface.Frame.PackedLayout.parse? field.text).map fun fmt => (raw,fmt.bytes))
    | _,_ => pure none
  let declared ← cellFormat? src
  if r.mode == .fresh && second.isNone && r.bounds.isNone && loan.isNone && packed.isNone && declared.isNone &&
      (ty.bind (← read).source.environment.shapes.indexed?).isNone then
    return ← view site src
  let s := src.site
  let len := s.token "len"
  let (start,stop) := r.bounds.getD (.literalAt s 0, match packed with
    | none => .field src len
    | some (root,n) => .binary (s.token "/") (.field root len) (.literalAt s n))
  let loop ← endpoints start stop
  let base := declared.elim src fun fmt => Expr.field src (s.token (if fmt.isPacket then "u8" else fmt.spelling))
  let width := declared.elim (packed.elim 1 Prod.snd) (·.layout.bytes)
  let selectItem := fun visible counter => do
    if r.mode == .place then
      let some (root :: fields) := components src | throw "expected a named collection"
      if loan.isSome || packed.isSome then throw "expected an indexed place for a place binder"
      let b := Surface.Frame.PlaceBinding.element (s.token root) fields (second.getD binder)
      return ← bindPlaceNames b [.saved counter]
    let i := Expr.name (if second.isSome then binder else {binder with text := visible})
    let at_ := fun key =>
      let cell := Expr.index base s key
      loan.elim cell fun op => Expr.unary op cell
    let key := (second.getD binder).text
    let ty ← typeFor (at_ i)
    let target ← if r.mode != .assign then introduce key ty
      else if (← get).scope.fieldNames[key]?.any (·.projected) then name key
      else ensure key ty
    -- Only a full traversal proves i * width fits by testing i < byteLength / width.
    let key ← if width == 1 then pure i
      else if r.bounds.isNone then pure (Expr.binary (s.token "*%") i (.literalAt s width))
      else pure (Expr.name (s.token (← byteOffset s visible width)))
    discard <| valueInto (at_ key) target
  return {loop with item := .indexed second.isNone selectItem}

private def Sequence.bounds (site : Site) (cursor : Token) : Sequence → Read Extent
  | .range lo hi => endpoints lo hi
  | .collection item src => Framed.collection site cursor item src
  | .table name idx => Framed.table site name idx

private def Item.deliver (item : Item) (site : Site) (dst index : String) : Read Unit := do
  match item with
  | .index => effect site "set" [dst, index]
  | .indexed hidden selectItem =>
    if !hidden then effect site "set" [dst, index]
    selectItem dst index
  | .view op base => effect site (op ++ ".load") [dst, base, index] .propagate
  | .table key _ _ =>
    effect site "set" [dst, index]
    effect site "call" [key, dst] .propagate

def iteration (step done_ : String) (body : Read Unit) : Read Unit := scopedBody do
  modify fun s => {s with scope := {s.scope with loop := some (done_, step, markOf s.scope.closing)}}
  body

private def Extent.describe (e : Extent) (binder : Token) (visible i test deliver step done_ : String) :
    Surface.Frame.CountLoop :=
  {binder, index := i, test, advance := step, stop := done_, limit := e.stop
   first := match e.item with | .table _ _ row => row | _ => e.first
   body := match e.item with | .table .. => none | _ => some deliver
   tables := match e.item with | .table key offsets _ => some (offsets, key) | _ => none
   item := match e.item with
     | .indexed true _ => none
     | .index | .indexed .. | .table .. => some (.index visible)
     | .view "bytes" base => some (.byte visible base)
     | .view _ base => some (.word visible base)}

def each (site : Site) (header : Phrase) (body : List Surface.Frame.PlaceBinding → Read Unit) : Read Unit := do
  let parser ← syntaxContext
  match h : rangeHead parser header with
  | .error reason => throw reason
  | .ok (binder, source) =>
    let extent ← source.bounds site binder
    nested do
      let hidden := extent.item matches .indexed true _
      let visible ← if hidden then temporary else introduce binder.text "word"
      let i ← if hidden then pure visible else if extent.item matches .table .. then pure extent.first else temporary
      let test ← label
      let deliver ← label
      let step ← label
      let exit_ ← label
      let count := extent.describe binder visible i test deliver step exit_
      let origin := RangeSite.mk header parser source count h
      modify fun s => {s with program := {s.program with ranges := s.program.ranges.push origin}}
      if extent.first != i then effect site "set" [i, extent.first]
      mark site test
      effect site "lt" [i, extent.stop] (.branch deliver exit_)
      mark site deliver
      extent.item.deliver site visible i
      let fields := match source with | .collection _ r => r.fields | _ => []
      iteration step exit_ (body fields)
      mark site step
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
