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
  | indexed (item : Token) (source : Expr)
  | table (name offsets row : String)

structure Extent where
  first : String
  stop : String
  item : Item

private def endpoints (lo hi : Expr) : Read Extent := do
  let first ← word lo
  let stop ← temporary
  let held ← holdBefore lo first hi
  discard <| value hi (some stop)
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

private def indexed (site : Site) (cursor item : Token) (source : Expr) : Read Extent := do
  let s := source.site
  let len := s.token "len"
  let mut n := Expr.field source len
  let mut k := Expr.name cursor
  if let .field root name := source then
    if let .ok layout := Core.ByteLayout.parse name.text then
      let (place,path) ← address source
      if (← typeOf (".".intercalate (place :: path))).isNone then
        let bytes := Expr.literal s layout.bytes
        n := .binary (s.token "/") (.field root len) bytes
        k := .binary (s.token "*") k bytes
  let loop ← endpoints (.literal site 0) n
  return {loop with item := .indexed item (.index source s k)}

private def Sequence.bounds (site : Site) (cursor : Token) : Sequence → Read Extent
  | .range lo hi => endpoints lo hi
  | .view src => Framed.view site src
  | .indexed item src => Framed.indexed site cursor item src
  | .table name idx => Framed.table site name idx

private def Item.deliver (item : Item) (site : Site) (dst index : String) : Read Unit := do
  match item with
  | .index => effect site "set" [dst, index]
  | .indexed name read_ =>
    effect site "set" [dst, index]
    let target ← introduce name.text (← typeFor read_)
    discard <| value read_ (some target)
  | .view op base => effect site (op ++ ".load") [dst, base, index] .propagate
  | .table key _ _ =>
    effect site "set" [dst, index]
    effect site "call" [key, dst] .propagate

def iteration (step done_ : String) (body : Read Unit) : Read Unit := nested do
  modify fun s => {s with scope := {s.scope with loop := some (done_, step)}}
  body

private def Extent.describe (e : Extent) (binder : Token) (visible i test deliver step done_ : String) :
    Surface.Frame.CountLoop :=
  {binder, index := i, test, advance := step, stop := done_, limit := e.stop
   first := match e.item with | .table _ _ row => row | _ => e.first
   body := match e.item with | .table .. => none | _ => some deliver
   tables := match e.item with | .table key offsets _ => some (offsets, key) | _ => none
   item := some <| match e.item with
     | .index | .indexed .. | .table .. => .index visible
     | .view "span" base => .word visible base
     | .view _ base => .byte visible base}

def each (site : Site) (header : Phrase) (body : Read Unit) : Read Unit := do
  let parser ← syntaxContext
  match h : rangeHead parser header with
  | .error reason => throw reason
  | .ok (binder, source) =>
    let extent ← source.bounds site binder
    nested do
      let visible ← introduce binder.text "word"
      let i ← if extent.item matches .table .. then pure extent.first else temporary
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
      iteration step exit_ body
      mark site step
      effect site "add" [i, i, "1"]
      goto site test
      mark site exit_

def repeatBody (site : Site) (ending : Repetition) (body : Read Unit) : Read Unit := do
  let begin ← label
  let test ← label
  let done_ ← label
  let after ← match ending with
    | .post words => pure (condition words done_ begin)
    | .times words => do
      let count ← liftM (words.read (← syntaxContext) Surface.expression)
      let remaining ← temporary
      discard <| value count (some remaining)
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
