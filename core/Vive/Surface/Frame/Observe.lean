-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.InputEdits
import Vive.Surface.Bounds

/-! Capture lexical operands and destinations for a separate proof query.
    The ordinary lowering does not allocate observation records. -/
namespace Vive.Surface.Frame.Observe

@[inline] def calculate (t : Token) (x y : String) (emit_ : Compile String) : Compile String := do
  if (← get).observed.isNone then return ← emit_
  let first := (← get).lines.size
  let wrap := (← get).logical.arithmetic.word == .wrapping
  let out ← emit_
  if (comparison? t.text).isNone && (← placeType out).any (← get).shapes.isWord then
    modify fun st =>
      let use : Calculation := ⟨t.text,wrap,x,y,out,first,st.lines.size,st.refusal?,true⟩
      {st with observed := st.observed.map fun o => {o with calculations := o.calculations.push use}}
  return out

/-- Observe the computed place before the compiler decides whether it
    needs a copy. This deliberately does not consult mayEdit. -/
@[inline] def read (place : String) (save : Compile String) : Compile String := do
  if (← get).observed.isNone then return ← save
  let start := (← get).lines.size
  let saved ← save
  let some ty ← placeType place | return saved
  let s ← get
  if s.isScalar ty || s.calls.abstractInput ty then
    modify fun st =>
      let held : ScalarRead := {place,saved,start}
      {st with observed := st.observed.map fun o => {o with pending := o.pending.push held}}
  return saved

/-- Finish all reads together, immediately before the consuming operation.
    Nested expressions have their own independent group. -/
def group (evaluate : Compile α) : Compile α := do
  let some outer := (← get).observed | return ← evaluate
  modify fun st => {st with observed := some {outer with pending := #[]}}
  let result ← evaluate
  modify fun st =>
    {st with observed := st.observed.map fun o =>
      let reads := o.pending.foldl (init := o.reads) fun xs rd =>
        if rd.start < st.lines.size then xs.push {rd with stop := st.lines.size} else xs
      {o with pending := outer.pending,reads}}
  return result

def words (left right : String) : Compile Bool := do
  let word := fun x => do return x.toNat?.isSome || (← placeType x).any (← get).shapes.isWord
  return (← word left) && (← word right)

private def predicate (operator : String) (negate : Bool) (left right : String)
    (alternatives : Alternatives) : Compile Unit := do
  unless ← words left right do return
  modify fun st =>
    let test : Predicate := ⟨operator,negate,left,right,st.lines.size,alternatives⟩
    {st with observed := st.observed.map fun o => {o with predicates := o.predicates.push test}}

@[inline] def condition (operator left right : String) (route : Option (BooleanContext String)) : Compile Unit := do
  if let some expected := route then predicate operator false left right (.condition expected)

@[inline] def test (operator : String) (negate : Bool) (left right : String)
    (yes no : Option String) : Compile Unit := do
  let st ← get
  if st.observed.isSome then predicate operator negate left right (.branch yes (no <|> st.refusal?))

@[inline] def choice (operator left right dst : String) (yes no : Nat) : Compile Unit := do
  if (← get).observed.isSome then predicate operator false left right (.select dst yes no)

end Vive.Surface.Frame.Observe
