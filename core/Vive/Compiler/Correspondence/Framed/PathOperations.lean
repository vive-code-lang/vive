-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Decisions

/-! Interpret a path through several indexed containers. For a
    view the next subscript consumes a projected view. For a
    resident it consumes a loan of the enclosing element or field.
    Release each loan after its last use in reverse order. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr)

private def borrowCell (site : Site) (step : Subscript) (place index : String)
    (target : Option String := none) : Read (String × Option String) := do
  let loan ← result target ("ref<" ++ step.element ++ ">")
  if step.kind == "mutslice" then
    let view ← temporary ("slice<" ++ step.element ++ ">")
    effect site "slice.view" [view,place] .propagate
    let ready ← checkpoint site
    effect site "slice.get" [loan,view,index] .propagate
    return (loan,some ready)
  effect site (Surface.Frame.residentBorrow step.kind) [loan,place,index] .propagate
  return (loan,none)

/-- Copy the selected cell. A slice of byte views lends the descriptor
    itself, whereas a storage element needs a short-lived reference. -/
def publishCell (site : Site) (step : Subscript) (place index dst : String) (borrowed : Bool) : Read String := do
  match step.kind,step.element with
  | "view",_ =>
    let key ← checkpoint site
    effect site "view.read" [dst,place,index] .propagate
    return key
  | "slice","bytes" =>
    let key ← checkpoint site
    effect site "slice.get" [dst,place,index] .propagate
    return key
  | _,_ =>
    let (loan,_) ← borrowCell site step place index
    let key ← checkpoint site
    effect site "dup" [dst,loan]
    effect site "drop" [loan]
    if borrowed then effect site "drop" [place]
    return key

def cell (site : Site) (step : Subscript) (place index dst : String)
    (borrowed := false) : Read Unit := do
  discard <| publishCell site step place index dst borrowed

private structure PathArg where
  expr : Expr
  position : Read {c : Windows.Coordinate // c.expr = expr}

private def PathArg.reading (e : Expr) (i : Input) : PathArg := ⟨e,do
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let first ← checkpoint e.site
  let index ← i.coordinateInput
  let ready ← checkpoint e.site
  return ⟨⟨e,scope,index,index,first,ready,ready⟩,rfl⟩⟩

private def PathArg.staged (c : Windows.Coordinate) : PathArg := ⟨c.expr,pure ⟨c,rfl⟩⟩

private def reading : (xs : List Expr) → List Input → Core.Result {args : List PathArg // args.map PathArg.expr = xs}
  | [],[] => .ok ⟨[],rfl⟩
  | e::es,x::xs => do
    let rest ← reading es xs
    return ⟨PathArg.reading e x::rest.val,by simp only [List.map_cons,PathArg.reading,rest.property]⟩
  | _,_ => .error "missing indexed subscript"

private structure Loaded (args : List PathArg) where
  coordinates : List Windows.Coordinate
  written : coordinates.map Windows.Coordinate.expr = args.map PathArg.expr
  ready : String

private structure Lent where
  place : String
  loans : List String
  ready? : Option String := none

private def Lent.release (x : Lent) (site : Site) : Read Unit := do
  for loan in x.loans do effect site "drop" [loan]

private inductive Access where
  | view (write : Bool) (value : String)
  | resident (dst : String)

private def projectView (site : Site) (write : Bool) (ty root index : String) (fields : List String) : Read Lent := do
  let child ← temporary ((if write then "mutview<" else "view<") ++ ty ++ ">")
  projectMember site child root index fields
  return ⟨child,[child],none⟩

private def lendField (site : Site) (ty root : String) (fields : List String)
    (target : Option String := none) : Read String := do
  let dst ← result target ("ref<" ++ ty ++ ">")
  effect site "borrow.place" ([dst,root] ++ fields)
  return dst

private def lendResident (site fieldSite : Site) (step : Subscript) (root i : String)
    (target : Option String) : Read Lent := do
  let (loan,ready?) ← borrowCell site step root i (if step.fields.isEmpty then target else none)
  if step.fields.isEmpty then return ⟨loan,[loan],ready?⟩
  let memberTy ← liftM ((← read).source.environment.shapes.project step.element step.fields)
  let member ← lendField fieldSite memberTy loan step.fields target
  return ⟨member,[member,loan],ready?⟩

private def lend (op : Access) (site : Site) (step : Subscript) (ty root i : String) : Read Lent :=
  match op with
  | .view write _ => projectView site write ty root i step.fields
  | .resident _ => lendResident site site step root i none

private def viewAction (site : Site) (write : Bool) (dst root i : String) : Read String := do
  let key ← checkpoint site
  if write then effect site "view.write" [root,i,dst] .propagate
  else effect site "view.read" [dst,root,i] .propagate
  return key

private def Access.finish (op : Access) (site : Site) (step : Subscript) (ty root i : String) : Read (String × Option String) := do
  match op with
  | .view write dst =>
    if step.fields.isEmpty then return (← viewAction site write dst root i,none)
    let child ← projectView site write ty root i step.fields
    let key ← viewAction site write dst child.place "0"
    child.release site
    return (key,none)
  | .resident dst =>
    let (loan,ready?) ← borrowCell site step root i
    let key ← checkpoint site
    if step.fields.isEmpty then effect site "dup" [dst,loan]
    else effect site "read.place" ([dst,loan] ++ step.fields)
    effect site "drop" [loan]
    return (key,ready?)

/-- Opening an exclusive child follows index evaluation and precedes
    the cell loan. The coordinate is consumed by the loan. -/
private def acquired (c : Windows.Coordinate) (ready? : Option String) :=
  {c with ready := ready?.getD c.ready, copied := ready?.getD c.copied}

private def walk (site : Site) (ty : String) (op : Access) (root : String) :
    List Subscript → (args : List PathArg) → Read (Loaded args)
  | [step],[arg] => do
    let v ← arg.position
    let (key,ready?) ← op.finish site step ty root v.val.saved
    return ⟨[acquired v.val ready?],by simp only [List.map_singleton,acquired,v.property],key⟩
  | step::next::steps,arg::args => do
    let v ← arg.position
    let loan ← lend op site step next.element root v.val.saved
    let rest ← walk site ty op loan.place (next::steps) args
    loan.release site
    return ⟨acquired v.val loan.ready? :: rest.coordinates,by
      simp only [List.map_cons,acquired,v.property,rest.written],rest.ready⟩
  | _,_ => throw "missing indexed subscript"

def writeView (site : Site) (p : Selected) (item : String) (coords : List Windows.Coordinate) : Read Unit := do
  discard <| walk site p.ty (.view true item) p.root p.steps.toList (coords.map PathArg.staged)

def Selected.view (p : Selected) := p.steps[0]?.any (·.kind == "view")

private def receiver (site : Site) (p : Selected) : Read Lent := do
  let root :: fields := p.root.splitOn "." | throw "missing indexed receiver"
  if p.view || fields.isEmpty then return ⟨p.root,[],none⟩
  let src ← lendField site (← typeOf p.root).get! root fields
  return ⟨src,[src],none⟩

/-- The caller decides whether the last field is a place operand or
    the origin of a new reference. Earlier projections lend each successive
    container before evaluating the next coordinate. -/
private def residentPath (site : Site) (p : Selected) (inputs : Array Input)
    (last : Subscript → String → String → Read String) : Read SequencePlace := do
  let mut indices := #[]
  let mut place := (← receiver site p).place
  for (step,i) in p.steps.zipIdx do
    if step.kind == "view" || (step.kind == "slice" && step.element == "bytes") then
      throw "expected a resident element"
    let some input := inputs[i]? | throw "missing indexed subscript"
    let pos ← (PathArg.reading input.term input).position
    indices := indices.push pos.val
    if i+1 == p.steps.size then place ← last step place pos.val.saved
    else place := (← lendResident site site step place pos.val.saved none).place
  return ⟨place,indices.toList⟩

def loanPath (site : Site) (p : Selected) (inputs : Array Input) : Read SequencePlace :=
  residentPath site p inputs fun step place i => do
    let (loan,_) ← borrowCell site step place i
    return ".".intercalate (loan :: step.fields)

def borrowPath (marker site : Site) (p : Selected) (inputs : Array Input)
    (target : Option String) : Read String := do
  let result ← residentPath site p inputs fun step place i => do
    return (← lendResident site marker step place i target).place
  return result.name

private def route (site : Site) (p : Selected) (inputs : Array Input) (dst : String) :
    Read {q : Indexed.PathRead // q.path = p.path ∧ q.output = dst} := do
  let names := (← get).scope.names
  let positions ← liftM (reading p.path.coordinates inputs.toList)
  let first ← checkpoint site
  let root ← receiver site p
  let op := if p.view then Access.view false dst else .resident dst
  let row ← walk site p.ty op root.place p.steps.toList positions.val
  root.release site
  let query := Indexed.PathRead.mk p.path names row.coordinates (row.written.trans positions.property) dst row.ready first
  return ⟨query,rfl,rfl⟩

def readPath (site : Site) (p : Selected) (inputs : Array Input) (dst : String) : Read Unit := do
  let q ← route site p inputs dst
  modify fun s =>
    let program := if p.view then {s.program with views := s.program.views.push q.val}
      else {s.program with residentReads := s.program.residentReads.push q.val}
    {s with program}

def CapturedPath (view : Bool) (e : Expr) (dst : String) (s : Environment) :=
  ∃ q ∈ (if view then s.program.views else s.program.residentReads).toList, q.path.rebuild = e ∧ q.output = dst

abbrev CapturedView := CapturedPath true

theorem readPath_recorded (ok : ((readPath site p inputs dst).run ctx).run s = .ok ((),out)) :
    CapturedPath p.view p.path.rebuild dst out := by
  obtain ⟨⟨q,_⟩,_,eq⟩ := Core.Result.bind_ok ok
  cases eq
  refine ⟨q.val,?_,congrArg PlacePath.rebuild q.property.1,q.property.2⟩
  cases p.view <;> simp

end Vive.Compiler.Correspondence.Framed

