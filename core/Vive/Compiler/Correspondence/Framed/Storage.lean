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

private def borrowCell (site : Site) (step : Subscript) (place index : String) : Read String := do
  let loan ← temporary ("ref<" ++ step.element ++ ">")
  let get_ := if step.kind == "buffer" then "buffer.borrow" else step.kind ++ ".get"
  effect site get_ [loan, place, index] .propagate
  return loan

/-- Copy the selected cell. A slice of byte views lends the descriptor
    itself, whereas a storage element needs a short-lived reference. -/
private def cell (site : Site) (step : Subscript) (place index dst : String)
    (borrowed := false) : Read Unit := do
  match step.kind, step.element with
  | "view", _ => effect site "view.read" [dst, place, index] .propagate
  | "slice", "bytes" => effect site "slice.get" [dst, place, index] .propagate
  | _, _ =>
    let loan ← borrowCell site step place index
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

private def resident (site : Site) (root dst : String) : List (Subscript × Input) → Read Unit
  | [] => throw "missing resident"
  | (step,pos) :: rest => do
    let index ← pos.word
    let loan ← borrowCell site step root index
    if rest.isEmpty then
      if step.fields.isEmpty then effect site "dup" [dst,loan]
      else effect site "read.place" ([dst,loan] ++ step.fields)
    else if step.fields.isEmpty then resident site loan dst rest
    else
      let ty ← liftM ((← read).source.environment.shapes.project step.element step.fields)
      let member ← temporary ("ref<" ++ ty ++ ">")
      effect site "borrow.place" ([member,loan] ++ step.fields)
      resident site member dst rest
      effect site "drop" [member]
    effect site "drop" [loan]

private def residents (site : Site) (p : Selected) (out : String) (coordinates : Array Input) : Read Unit := do
  let steps := p.steps.toList.zip coordinates.toList
  let root :: fields := p.root.splitOn "." | throw "missing indexed receiver"
  if fields.isEmpty then return ← resident site root out steps
  let ty := (← typeOf p.root).get!
  let view ← temporary ("ref<" ++ ty ++ ">")
  effect site "borrow.place" ([view,root] ++ fields)
  resident site view out steps
  effect site "drop" [view]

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
  if late then
    -- Observe the enclosing value before any inner index can edit it.
    let row ← if index.isSome then base.toInput.word else (base.element?.getD base.toInput).word
    if let some pos := index then cell site step row (← pos.word) out
    else effect site "read.place" ([out,row] ++ step.fields)
    effect site "clear" [row]
  else if p.steps[0]?.any (·.kind == "view") then
    viewPath site p.ty (.read out) p.root (p.steps.toList.zip (coordinates.toList.map Input.word))
  else residents site p out coordinates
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
  | [] => do
    let old ← temporary ((← typeOf value).get!)
    effect site "move" [root,old]
    effect site "move" [value,root]
    effect site "move" [old,value]
  | (step, i) :: rest => do
    let item ← if rest.isEmpty && step.fields.isEmpty then pure value else do
      let tmp ← temporary step.element
      cell site step root i tmp
      exchange site value (".".intercalate (tmp :: step.fields)) rest
      pure tmp
    effect site (step.kind ++ ".exchange") [root,i,item] .propagate
    if item != value then effect site "clear" [item]

/-- Body of a resident edit, in the lexical context of its assignment.
    Its arguments are the borrowed row, the remaining coordinates and
    the replacement. The replacement slot receives the old value. -/
private def editor (site : Site) (origin : WrittenStore) (first : Subscript)
    (tail : List Subscript) (ty : String) : Read Program := do
  let writing ← liftM origin.resident
  let indices := writing.arguments
  let slots := writing.slots first.element ty
  let place := ".".intercalate ("row" :: first.fields)
  let body : Read Unit := do
    exchange site "value" place (tail.zip indices)
    append site (.finish true)
    if (← get).propagated then
      mark site "(ordinary refusal)"
      append site (.finish false)
  let from_ := (← get).program.scopePath
  let start : Environment := {types := Std.HashMap.ofList slots}
  let (_,out) ← liftM ((body.run (← read)).run start)
  return {out.program with scopePath := from_, origin := .resident writing first.element ty}

private def edit (site : Site) (first : Subscript) (tail : List Subscript) (p : Selected)
    (coords : List Surface.Frame.ScalarRead) (value : String) (origin : Option WrittenStore) : Read Unit := do
  let selectors := (first :: tail).map (fun step => ".".intercalate step.fields)
  let key := "_".intercalate ((first.element :: selectors).map Identifier.component)
  let (w,created) ← intern "exchange" key
  if created then
    if let some src := origin then
      let body ← editor site src first tail p.ty
      modify fun s => {s with workers := s.workers.push (w.declaration,body)}
  let args ← coords.mapM fun x => do
    let dst ← temporary
    effect site "set" [dst,x.saved]
    return dst
  effect site "edit.call" ([w.target,p.root] ++ args ++ [value]) .propagate

def replaceCell? (site : Site) (target : Term) (rhs : Input) (origin : Option WrittenStore := none) : Read Bool := do
  let some p ← selected? target.term | return false
  let coords ← positions target.coordinates.toList rhs.term
  let item ← temporary p.ty
  discard <| rhs.eval (some item)
  consumes coords
  let first :: tail := p.steps.toList | throw "missing indexed path"
  if first.kind == "buffer" && (!tail.isEmpty || !first.fields.isEmpty) then
    edit site first tail p coords item origin
  else if first.kind == "view" then
    viewPath site p.ty (.write item) p.root (p.steps.toList.zip (coords.map (pure ·.saved)))
  else exchange site item p.root (p.steps.toList.zip (coords.map (·.saved)))
  effect site "clear" [item]
  return true

end Vive.Compiler.Correspondence.Framed
