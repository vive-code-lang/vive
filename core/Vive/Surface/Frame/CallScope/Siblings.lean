-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- A tuple of windows uses one grant when any sibling needs exclusive access. -/
def Sibling.results? {m : Type → Type} [Monad m] (calls : Callables)
    (placeType : String → m (Option String)) (valueType : Expr → m String)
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
  return (loans.filter grouped).map (·.map calls.spelling)

def Sibling.callable (origin : Source.Line) (types : List String) : Callable :=
  {modulePath := none, origin, typeParams := [],frame := Sibling.frame types}

end Vive.Surface.Frame
