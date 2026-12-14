-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.CallScope.Storage

/-! A call may lend several disjoint ranges of the same parent.
    Its grant worker retains the inputs and returns one child per range. -/
namespace Vive.Surface.Frame

structure Sibling where
  position : Nat
  name : String
  ty : Core.Ty

def Callables.siblings (s : Callables) (sources : List String) (fields : List Source.Formal)
    (place : Nat → Source.Formal → String) : Std.HashMap String (Array Sibling) := Id.run do
  let mut groups := Std.HashMap.ofList (sources.map (·, #[]))
  for (f,i) in fields.zipIdx do
    let src := place i f
    if groups.contains src then
      if let some ty := (f.type.bind s.storageType?).filter Core.Ty.isWindow then
        groups := groups.modify src (·.push ⟨i,f.name,ty⟩)
  return groups.filter fun _ group => group.size > 1 && group.any (·.ty.isExclusiveView)

/-- A generic loan takes its access mode from the formal and its
    element type from the view or resident sequence. -/
def Sibling.loans (calls : Callables) (group : Array Sibling) (actual : Option Core.Ty) : List String :=
  let elem? := actual.bind fun ty => if let .view _ t := ty then some t else ty.sliceElement?
  group.toList.map fun w => calls.spelling <| match w.ty, elem? with
    | .view edit _, some elem => .view edit elem
    | ty, _ => ty

def Sibling.key (types : List String) :=
  "windows_" ++ "_".intercalate (types.map Identifier.component)

def Sibling.frame (types : List String) : Source.Signature :=
  let ins := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"src{i}",type := some ty,live := true}
  let outs := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"dst{i}",type := some s!"{ty}@src{i}",live := false}
  {entry := ins ++ outs,ok := ⟨true,(List.range types.length).map fun i => s!"dst{i}"⟩,err := ⟨true,[]⟩}

private def windowSource? : Expr → Option (List String)
  | .window parent .. | .unary {text := "edit", ..} (.window parent ..) => do
    let (.name root,fields) := fieldPath parent | none
    return root.text :: fields
  | _ => none

private abbrev Cut := Expr × Core.Ty × Core.Ty

private structure Partition where
  root : Expr
  cuts : List Cut
  reverse : Bool

/-- Read a contiguous partition of one parent in either order. The
    endpoints must be effect-free to cut the largest prefix first. -/
private def Sibling.partition? (values : List Expr) (roots : List (List String))
    (loans : List Core.Ty) : Option Partition := do
  let head :: _ :: _ :: _ := values | none
  guard (roots.tail.all (· == roots.head!))
  let .window _ _ _ stop := plain head | none
  let reverse := suffix stop
  let parts := values.zip loans
  let (first,left) :: rest := if reverse then parts.reverse else parts | none
  let .window root _ (.literal _ 0) a := plain first | none
  let cuts ← walk left a [] rest
  -- Literals and empty prefixes can already use the ordinary grant.
  guard (cuts.any (·.1 matches .name ..) && !cuts.tail.all (·.1 matches .literal _ 0))
  let (_,edit) ← parts.find? fun (e,ty) =>
    ty.isExclusiveView && !(plain e matches .window _ _ _ (.literal _ 0))
  guard (loans.all (·.acceptsCallArg edit))
  return ⟨root,cuts,reverse⟩
where
  plain : Expr → Expr
    | .unary {text := "edit", ..} e => e
    | e => e
  suffix (e : Expr) := e.windowEnd?.getD e matches .name {text := "..", ..}
  same : Expr → Expr → Bool
    | .literal _ x, .literal _ y => x == y
    | .name x, .name y => x.text == y.text
    | _, _ => false
  walk (left : Core.Ty) (prev : Expr) (cuts : List Cut) :
      List (Expr × Core.Ty) → Option (List Cut)
    | [] => none
    | (e,right) :: rest => do
      let .window _ _ a n := plain e | none
      guard (same prev a)
      let cuts := (prev,left,right) :: cuts
      if rest.isEmpty then
        guard (suffix n)
        return cuts
      let b ← match a, n with
        | _, .unary {text := "window end", ..} b => some b
        | .literal _ 0, b => some b
        | .literal _ i, .literal t k => some (.literal t (i+k))
        | _, _ => none
      -- A prefix must allow writes if any window inside it needs them.
      walk (if right.isExclusiveView then right else left) b cuts rest

/-- Repeated parents need a common grant when a sibling can write. -/
def Sibling.results? {m : Type → Type} [Monad m] (calls : Callables)
    (placeType : String → m (Option String)) (valueType : Expr → m String)
    (grant : Site → List String → List Expr → Option (List String) → m (List String))
    (assign : Site → Option String → String → m String)
    (dst : Option (List String)) (values : List Expr) : m (Option (List String)) := do
  let _ :: _ :: _ := values | return none
  let some roots := values.mapM windowSource? | return none
  if roots.Nodup || (dst.isNone && !values.any (· matches .unary ..)) then return none
  let types ← match dst with
    | some names => names.mapM placeType
    | none => values.mapM fun e => some <$> valueType e
  let loans := types.mapM fun name => match name.bind calls.storageType? with
    | some (.slice elem) => if dst.isNone then some (Core.Ty.view false elem) else none
    | ty => ty.filter Core.Ty.isWindow
  let grouped (ts : List Core.Ty) := (ts.zip roots).any fun (ty,src) => ty.isExclusiveView && roots.count src > 1
  let some loans := loans.filter grouped | return none
  let site := values.head!.site
  let some p := partition? values roots loans | some <$> grant site (loans.map calls.spelling) values dst
  -- The right child is final. Each earlier cut narrows the left child.
  let mut results : List String := []
  for (cut,left,right) in p.cuts do
    let source := results.head?.elim p.root (fun slot => .name (site.token slot))
    let half (ty : Core.Ty) (a b : Expr) :=
      let arg := Expr.window source site a b
      if ty.isExclusiveView then Expr.unary (site.token "edit") arg else arg
    let end_ := Expr.windowEnd (site.token "..") (.name (site.token ".."))
    let pair ← grant site [calls.spelling left,calls.spelling right]
      [half left (.literalAt site 0) cut, half right cut end_] none
    results := pair ++ results.tail
  let ordered := if p.reverse then results.reverse else results
  let some names := dst | return some ordered
  some <$> (names.zip ordered).mapM (fun (dest,src) => assign site (some dest) src)

def Sibling.callable (origin : Source.Line) (types : List String) : Callable :=
  {modulePath := none, origin, typeParams := [],frame := Sibling.frame types}

end Vive.Surface.Frame
