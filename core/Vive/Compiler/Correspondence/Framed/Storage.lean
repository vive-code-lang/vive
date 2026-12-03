-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Decisions

/-! Select a field or index from its receiver type. Host views retain
    the declared path at every step. Indexed storage obtains a loan
    for the selected cell, releases it after the copy and publishes a
    replacement through the receiver's checked exchange. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr)

private def hostStep (path : Surface.Host.Path) (base : Input) (coordinate : Option Input)
    (target : Option String) : Read String := do
  let some step := path.steps.back? | throw "expected a host selection"
  let some storage := Surface.Host.storage path.type | throw "unknown host field representation"
  let from_ ← base.eval none
  let directly := (← target.mapM typeOf).join == some storage
  let dst ← result (if directly then target else none) storage
  match step with
  | .field site owner field _ => effect site "field" [dst, from_, owner ++ "." ++ field]
  | .index site _ _ =>
    let some pos := coordinate | throw "missing host index"
    effect site "get" [dst, from_, ← pos.word] .propagate
  | .length site => effect site "len" [dst, from_]
  if directly then return dst
  put base.term.site target dst

/-- Copy the selected cell. A slice of byte views lends the descriptor
    itself, whereas a storage element needs a short-lived reference. -/
private def cell (site : Site) (step : Subscript) (place index dst : String)
    (borrowed := false) : Read Unit := do
  match step.kind, step.element with
  | "view", _ => effect site "view.read" [dst, place, index] .propagate
  | "slice", "bytes" => effect site "slice.get" [dst, place, index] .propagate
  | kind, ty =>
    let loan ← temporary ("ref<" ++ ty ++ ">")
    let get_ := if kind == "buffer" then "buffer.borrow" else kind ++ ".get"
    effect site get_ [loan, place, index] .propagate
    effect site "dup" [dst, loan]
    effect site "drop" [loan]
    if borrowed then effect site "drop" [place]

inductive Access where
  | read (destination : String)
  | write (value : String)

private def Access.run (site : Site) (root index : String) : Access → Read Unit
  | .read dst => effect site "view.read" [dst,root,index] .propagate
  | .write src => effect site "view.write" [root,index,src] .propagate

/-- A path through a view lends each selected array to the next
    subscript. The innermost projection is released first. -/
private def viewPath (site : Site) (ty : String) (access : Access) (root : String) :
    List (Subscript × Read String) → Read Unit
  | [] => access.run site root "0"
  | (step,coordinate) :: rest => do
    let i ← coordinate
    if rest.isEmpty && step.fields.isEmpty then return ← access.run site root i
    let element := rest.head?.elim ty (·.1.element)
    let mode := match access with | .read _ => "view" | .write _ => "mutview"
    let child ← temporary (mode ++ "<" ++ element ++ ">")
    effect site "view.project" ([child,root,i] ++ step.fields) .propagate
    viewPath site ty access child rest
    effect site "drop" [child]

private def selectedRead (site : Site) (p : Selected) (base : Term)
    (index : Option Input) (coordinates : Array Input) (target : Option String) : Read String := do
  let some step := p.steps.back? | throw "missing subscript"
  if p.steps.size == 1 && step.fields.isEmpty then
    let some pos := index | throw "missing coordinate"
    let (root,fields) ← address base.term
    let place ← if fields.isEmpty then pure root else borrow site base.term none
    let out ← result target p.ty
    cell site step place (← pos.word) out (!fields.isEmpty)
    return out
  let out ← result target p.ty
  let late := coordinates.toList.tail.any (mayWrite ·.term)
  if p.steps[0]?.any (·.kind == "view") && !late then
    viewPath site p.ty (.read out) p.root (p.steps.toList.zip (coordinates.toList.map Input.word))
  else
    -- Observe the enclosing value before any inner index can edit it.
    let row ← (base.element?.getD base.toInput).word
    if let some pos := index then
      let fields := p.steps.pop.back?.elim [] Subscript.fields
      cell site step (".".intercalate (row :: fields)) (← pos.word) out
    else effect site "read.place" ([out,row] ++ step.fields)
    effect site "clear" [row]
  return out

private def readPlace (e : Expr) (base : Term) (index : Option Input) (coordinates : Array Input)
    (dst : Option String) : Read String := do
  if let some path ← hostPath? e then return ← hostStep path base.toInput index dst
  if let some p ← selected? e then return ← selectedRead e.site p base index coordinates dst
  let some pos := index | projection e dst
  load e.site base.term pos.word dst

def selection (e : Expr) (base : Term) (index : Option Input) : Term :=
  let coordinates := index.elim base.coordinates base.coordinates.push
  let whole := if index.isSome then none else some (base.element?.getD base.toInput)
  {scalar e (readPlace e base index coordinates) with coordinates, element? := whole}

private def positions (xs : List Input) (rhs : Expr) : Read (List Surface.Frame.ScalarRead) := do
  let mut remaining := xs.countP (mayWrite ·.term)
  let mut reads := #[]
  for x in xs do
    if mayWrite x.term then remaining := remaining - 1
    let index ← x.word
    let r ← if remaining > 0 then hold x.term index true else holdBefore x.term index rhs
    reads := reads.push r
  return reads.toList

/-- Replace a nested value by rebuilding its enclosing elements from
    the inside out. Each exchange occurs after its child succeeded. -/
private def exchange (site : Site) (value root : String) : List (Subscript × String) → Read Unit
  | [] => publishValue site value root
  | (step, i) :: rest => do
    let item ← if rest.isEmpty && step.fields.isEmpty then pure value else do
      let tmp ← temporary step.element
      cell site step root i tmp
      exchange site value (".".intercalate (tmp :: step.fields)) rest
      pure tmp
    effect site (step.kind ++ ".exchange") [root,i,item] .propagate
    effect site "clear" [item]

def replaceCell? (site : Site) (target : Term) (rhs : Input) : Read Bool := do
  let some p ← selected? target.term | return false
  let coords ← positions target.coordinates.toList rhs.term
  let item ← temporary p.ty
  discard <| rhs.eval (some item)
  consumes coords
  if p.steps[0]?.any (·.kind == "view") then
    viewPath site p.ty (.write item) p.root (p.steps.toList.zip (coords.map (pure ·.saved)))
    effect site "clear" [item]
  else exchange site item p.root (p.steps.toList.zip (coords.map (·.saved)))
  return true

end Vive.Compiler.Correspondence.Framed
