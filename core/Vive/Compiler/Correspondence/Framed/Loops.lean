-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Branches

/-! A half-open range reads the first endpoint before evaluating the
    second. Its visible binder is a fresh lexical place. A continue
    advances the private cursor, and a break leaves the loop. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site Token Parse)

inductive Sequence where
  | range (first stop : Expr)
  | view (source : Expr)
  | table (name : String) (index : Expr)

private def sequence : Parse (Token × Sequence) := do
  let token ← Surface.take
  let binder := {token with text := Surface.Frame.symbolText token}
  Surface.expect "in"
  let source ← Surface.expression
  if ← Surface.accept ".." then return (binder, .range source (← Surface.expression))
  if let .index (.field (.name t) f) _ row := source then
    if f.text == "rows" then return (binder, .table t.text row)
  return (binder, .view source)

inductive Item where
  | index
  | view (op base : String)
  | table (name : String)

structure Extent where
  first : String
  stop : String
  item : Item

private def endpoints (lo hi : Expr) : Read Extent := do
  let first ← word lo
  let stop ← temporary
  let held ← hold lo first (mayWrite hi)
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
  let some (some offsets) := (← read).source.environment.tables[key]? | throw "missing row offsets"
  let row ← word index
  let first ← temporary
  let stop ← temporary
  effect site "set" [first, row]
  effect site "call" [offsets, first] .propagate
  effect site "add" [stop, row, "1"]
  effect site "call" [offsets, stop] .propagate
  return ⟨first, stop, .table key⟩

private def Sequence.bounds (site : Site) : Sequence → Read Extent
  | .range lo hi => endpoints lo hi
  | .view src => Framed.view site src
  | .table name idx => Framed.table site name idx

private def Item.deliver (item : Item) (site : Site) (dst index : String) : Read Unit := do
  match item with
  | .index => effect site "set" [dst, index]
  | .view op base => effect site (op ++ ".load") [dst, base, index] .propagate
  | .table key =>
    effect site "set" [dst, index]
    effect site "call" [key, dst] .propagate

def iteration (step done_ : String) (body : Read Unit) : Read Unit := nested do
  modify fun s => {s with scope := {s.scope with loop := some (done_, step)}}
  body

def each (site : Site) (header : Phrase) (body : Read Unit) : Read Unit := do
  let (binder, source) ← liftM (header.read (← syntaxContext) sequence)
  let extent ← source.bounds site
  nested do
    let visible ← introduce binder.text "word"
    let i ← if extent.item matches .table _ then pure extent.first else temporary
    let test ← label
    let deliver ← label
    let step ← label
    let exit_ ← label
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

inductive Repetition where
  | times (count : Phrase)
  | post (test : Phrase)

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
