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

private structure ViewArg where
  expr : Expr
  position : Read {c : Windows.Coordinate // c.expr = expr}

private def ViewArg.reading (e : Expr) (i : Input) : ViewArg := ⟨e,do
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let first ← checkpoint e.site
  let index ← i.word
  let ready ← checkpoint e.site
  return ⟨⟨e,scope,index,index,first,ready,ready⟩,rfl⟩⟩

private def ViewArg.staged (c : Windows.Coordinate) : ViewArg := ⟨c.expr,pure ⟨c,rfl⟩⟩

private def reading : (xs : List Expr) → List Input → Core.Result {args : List ViewArg // args.map ViewArg.expr = xs}
  | [],[] => .ok ⟨[],rfl⟩
  | e::es,x::xs => do
    let rest ← reading es xs
    return ⟨ViewArg.reading e x::rest.val,by simp only [List.map_cons,ViewArg.reading,rest.property]⟩
  | _,_ => .error "missing view subscript"

private structure Loaded (args : List ViewArg) where
  coordinates : List Windows.Coordinate
  written : coordinates.map Windows.Coordinate.expr = args.map ViewArg.expr
  ready : String

private def Access.at_ (op : Access) (site : Site) (root index : String) : Read String := do
  let key ← checkpoint site
  op.run site root index
  return key

/-- A path through a view lends each selected array to the next
    subscript. The innermost projection is released first. -/
private def viewPath (site : Site) (ty : String) (access : Access) (root : String) :
    List Subscript → (args : List ViewArg) → Read (Loaded args)
  | [],[] => do return ⟨[],rfl,←access.at_ site root "0"⟩
  | step :: steps,arg :: rest => do
    let val ← arg.position
    let i := val.val.saved
    if end_ : rest.isEmpty && step.fields.isEmpty then
      have nil : rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp end_).1
      return ⟨[val.val],by simp only [nil,List.map_cons,List.map_nil,val.property],←access.at_ site root i⟩
    let element := steps.head?.elim ty (·.element)
    let mode := match access with | .read _ => "view" | .write _ => "mutview"
    let child ← temporary (mode ++ "<" ++ element ++ ">")
    effect site "view.project" ([child,root,i] ++ step.fields) .propagate
    let tail_ ← viewPath site ty access child steps rest
    effect site "drop" [child]
    return ⟨val.val::tail_.coordinates,by simp only [List.map_cons,val.property,tail_.written],tail_.ready⟩
  | _,_ => throw "missing view subscript"

private def viewRead (site : Site) (p : Selected) (inputs : Array Input) (out : String) : Read Unit := do
  let names := (← get).scope.names
  let positions ← liftM (reading p.path.coordinates inputs.toList)
  let loaded ← viewPath site p.ty (.read out) p.root p.steps.toList positions.val
  let query := Indexed.Views.Query.mk p.path names loaded.coordinates (loaded.written.trans positions.property) out loaded.ready
  modify fun s => {s with program := {s.program with views := s.program.views.push query}}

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

private def content (step : Subscript) : Indexed.Cells.Kind :=
  match step.kind,step.element with
  | "view", _ => .view
  | "slice", "bytes" => .descriptor
  | _, _ => .resident

private def cellQuery (step : Subscript) (site : Site) (base : Expr) (pos : Input) (first row out : String)
    (snapshot borrowed : Bool) : Read {q : Indexed.Cells.Query // q.expr = .index base site pos.term ∧ q.snapshot = snapshot} := do
  let before ← checkpoint pos.term.site
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let index ← pos.word
  let ready ← checkpoint pos.term.site
  cell site step row index out borrowed
  if snapshot then effect site "clear" [row]
  let coord := Windows.Coordinate.mk pos.term scope index index before ready ready
  let query := Indexed.Cells.Query.mk base site coord (content step) first row out snapshot
  return ⟨query,rfl,rfl⟩

private def readCell (step : Subscript) (site : Site) (base : Expr) (pos : Input) (first row out : String)
    (snapshot borrowed : Bool) : Read String := do
  let q ← cellQuery step site base pos first row out snapshot borrowed
  modify fun s => {s with program := {s.program with lookups := s.program.lookups.push q.val}}
  return q.val.output

private theorem readCell_recorded (pos : Input)
    (read_ : ((readCell step site base pos first row out snapshot borrowed).run ctx).run s = .ok (dst,done)) :
    ∃ q ∈ done.program.lookups.toList, q.expr = .index base site pos.term ∧ q.snapshot = snapshot ∧ q.output = dst := by
  obtain ⟨⟨q,st⟩,_,eq⟩ := Core.Result.bind_ok read_
  cases eq
  exact ⟨q.val,by simp,q.property.1,q.property.2,rfl⟩

private def singleCell (step : Subscript) (site : Site) (base : Term) (pos : Input)
    (target : Option String) (ty : String) : Read String := do
  let first ← checkpoint base.term.site
  let (root,fields) ← address base.term
  let place ← if fields.isEmpty then pure root else borrow site base.term none
  let out ← result target ty
  readCell step site base.term pos first place out false (!fields.isEmpty)

private def snapshotCell (step : Subscript) (site : Site) (base : Term) (pos : Input) (out : String) : Read String := do
  let first ← checkpoint base.term.site
  let row ← base.toInput.word
  readCell step site base.term pos first row out true false

def snapshotNeeded (coordinates : Array Input) := coordinates.toList.tail.any (mayWrite ·.term)

def singleIndex (p : Selected) (step : Subscript) := p.steps.size == 1 && step.fields.isEmpty

private def selectedRead (site : Site) (p : Selected) (base : Term)
    (index : Option Input) (coordinates : Array Input) (target : Option String) : Read String := do
  let some step := p.steps.back? | throw "missing subscript"
  if singleIndex p step then
    let some pos := index | throw "missing coordinate"
    return ← singleCell step site base pos target p.ty
  let out ← result target p.ty
  if snapshotNeeded coordinates then
    if let some pos := index then return ← snapshotCell step site base pos out
    let row ← (base.element?.getD base.toInput).word
    effect site "read.place" ([out,row] ++ step.fields)
    effect site "clear" [row]
  else if p.steps[0]?.any (·.kind == "view") then
    viewRead site p coordinates out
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

def CapturedLookup (e : Expr) (snapshot : Bool) (dst : String) (s : Environment) :=
  ∃ q ∈ s.program.lookups.toList, q.expr = e ∧ q.snapshot = snapshot ∧ q.output = dst

private theorem selected_recorded (base : Term) (pos : Input) {p : Selected} (last : p.steps.back? = some step)
    (category : singleIndex p step || snapshotNeeded coordinates)
    (ran : ((selectedRead site p base (some pos) coordinates target).run ctx).run state = .ok (dst,out)) :
    CapturedLookup (.index base.term site pos.term) (!singleIndex p step) dst out := by
  unfold selectedRead at ran
  rw [last] at ran
  unfold singleIndex at *
  cases h : p.steps.size == 1 && step.fields.isEmpty
  · simp only [h,Bool.false_or] at category
    simp only [h,Bool.false_eq_true,category,↓reduceIte,bind_pure] at ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    exact readCell_recorded pos tail_
  · simp only [h,↓reduceIte,bind_pure] at ran
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok ran
    obtain ⟨⟨⟨_,_⟩,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    dsimp only at tail_
    split at tail_
    all_goals
      obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
      try exact readCell_recorded pos tail_
    obtain ⟨⟨_,_⟩,_,tail_⟩ := Core.Result.bind_ok tail_
    exact readCell_recorded pos tail_

theorem selection_recorded (base : Term) (pos : Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (category : singleIndex p step || snapshotNeeded (base.coordinates.push pos))
    (ran : (((selection e base (some pos)).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedLookup (.index base.term e.site pos.term) (!singleIndex p step) dst out := by
  change ((readPlace e base (some pos) (base.coordinates.push pos) target).run ctx).run state = _ at ran
  obtain ⟨⟨_,_⟩,seen,tail_⟩ := Core.Result.bind_ok ran
  cases Except.ok.inj (host.symm.trans seen)
  obtain ⟨⟨_,_⟩,place,tail_⟩ := Core.Result.bind_ok tail_
  cases Except.ok.inj (typed.symm.trans place)
  dsimp only at tail_
  simp only [bind_pure] at tail_
  exact selected_recorded base pos last category tail_

def CapturedView (e : Expr) (dst : String) (s : Environment) :=
  ∃ q ∈ s.program.views.toList, q.path.rebuild = e ∧ q.output = dst

private theorem viewRead_recorded
    (ok : ((viewRead site p inputs dst).run ctx).run s = .ok ((),out)) :
    CapturedView p.path.rebuild dst out := by
  obtain ⟨⟨args,_⟩,_,pos⟩ := Core.Result.bind_ok ok
  obtain ⟨⟨row,_⟩,_,eq⟩ := Core.Result.bind_ok pos
  cases eq
  exact ⟨⟨p.path,s.scope.names,row.coordinates,row.written.trans args.property,dst,row.ready⟩,by simp,rfl,rfl⟩

theorem selection_view (base : Term) (pos : Option Input)
    (host : ((hostPath? e).run ctx).run state = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,ready))
    (last : p.steps.back? = some step)
    (nested : singleIndex p step = false)
    (quiet : snapshotNeeded (selection e base pos).coordinates = false)
    (view : p.steps[0]?.any (·.kind == "view"))
    (ran : (((selection e base pos).eval target).run ctx).run state = .ok (dst,out)) :
    CapturedView e dst out := by
  change ((readPlace e base pos (selection e base pos).coordinates target).run ctx).run state = _ at ran
  obtain ⟨⟨_,_⟩,seen,tail_⟩ := Core.Result.bind_ok ran
  cases Except.ok.inj (host.symm.trans seen)
  obtain ⟨⟨_,_⟩,place,tail_⟩ := Core.Result.bind_ok tail_
  cases Except.ok.inj (typed.symm.trans place)
  dsimp only at tail_
  simp only [bind_pure,selectedRead,last,nested,quiet,view,Bool.false_eq_true,↓reduceIte] at tail_
  obtain ⟨⟨_,_⟩,_,u⟩ := Core.Result.bind_ok tail_
  obtain ⟨⟨_,_⟩,read_,eq⟩ := Core.Result.bind_ok u
  cases eq
  have found := viewRead_recorded read_
  rw [PlacePath.exact (selected_source typed)] at found
  exact found

structure Indexed.Inputs extends ResidentSource where
  rhs : Input
  source : rhs.term = value
  terms : List Input
  positions : terms.map Input.term = path.coordinates

private abbrev Pairing := Surface.Frame.ScalarRead × Windows.Coordinate

private def positions (rhs : Expr) (remaining : Nat) : (xs : List Input) →
    Read {ps : List Pairing // (ps.map Prod.snd).map Windows.Coordinate.expr = xs.map Input.term}
  | [] => pure ⟨[],rfl⟩
  | x :: xs => do
    let count := if mayWrite x.term then remaining - 1 else remaining
    let state ← get
    let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
    let first ← checkpoint x.term.site
    let index ← x.word
    let ready ← checkpoint x.term.site
    let r ← if count > 0 then hold x.term index true else holdBefore x.term index rhs
    let c := Windows.Coordinate.mk x.term scope index r.saved first ready ready
    let rest ← positions rhs count xs
    return ⟨(r,c)::rest.val,by simp only [List.map_cons,c,rest.property]⟩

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
private def editor (site : Site) (writing : ResidentSource) (first : Subscript)
    (tail : List Subscript) (ty : String) : Read Program := do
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
    (coords : List Surface.Frame.ScalarRead) (value : String) (origin : ResidentSource) : Read Unit := do
  let selectors := (first :: tail).map (fun step => ".".intercalate step.fields)
  let key := "_".intercalate ((first.element :: selectors).map Identifier.component)
  let (w,created) ← intern "exchange" key
  if created then
    let body ← editor site origin first tail p.ty
    modify fun s => {s with workers := s.workers.push (w.declaration,body)}
  let args ← coords.mapM fun x => do
    let dst ← temporary
    effect site "set" [dst,x.saved]
    return dst
  effect site "edit.call" ([w.target,p.root] ++ args ++ [value]) .propagate

private def replacement (site : Site) (p : Selected) (target : Indexed.Inputs) :
    Read {r : Indexed.Store // r.toResidentSource = target.toResidentSource} := do
  let rhs := target.rhs
  let names := (← get).scope.names
  let saved ← positions rhs.term (target.terms.countP (mayWrite ·.term)) target.terms
  let coords := saved.val.map Prod.fst
  let start ← checkpoint rhs.term.site
  let item ← temporary p.ty
  discard <| rhs.eval (some item)
  let ready ← checkpoint rhs.term.site
  consumes coords
  let first :: tail := p.steps.toList | throw "missing indexed path"
  if first.kind == "buffer" && (!tail.isEmpty || !first.fields.isEmpty) then
    edit site first tail p coords item target.toResidentSource
  else if first.kind == "view" then
    discard <| viewPath site p.ty (.write item) p.root p.steps.toList (saved.val.map (ViewArg.staged ∘ Prod.snd))
  else exchange site item p.root (p.steps.toList.zip (coords.map (·.saved)))
  effect site "clear" [item]
  let store := Indexed.Store.mk target.toResidentSource names (saved.val.map Prod.snd)
    (saved.property.trans target.positions) first.kind item start ready
  return ⟨store,rfl⟩

def replaceCell (site : Site) (place : Selected) (target : Indexed.Inputs) : Read Unit := do
  let r ← replacement site place target
  modify fun s => {s with program := {s.program with stores := s.program.stores.push r.val}}

theorem replaceCell_recorded (h : ((replaceCell site p lhs).run ctx).run s = .ok ((),done)) :
    ∃ store ∈ done.program.stores.toList, store.toResidentSource = lhs.toResidentSource := by
  obtain ⟨⟨r,state⟩,_,eq⟩ := Core.Result.bind_ok h
  cases eq
  exact ⟨r.val,by simp,r.property⟩

end Vive.Compiler.Correspondence.Framed
