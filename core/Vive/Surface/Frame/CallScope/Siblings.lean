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
def Sibling.loans (group : Array Sibling) (actual : Option Core.Ty) : List Core.Ty :=
  let elem? := actual.bind fun ty => if let .view _ t := ty then some t else ty.sliceElement?
  group.toList.map fun w => match w.ty, elem? with
    | .view edit _, some elem => .view edit elem
    | ty, _ => ty

/-- A whole view can accompany a disjoint empty window. Express both
    in the same units when issuing the sibling loans. -/
def Sibling.arguments {m : Type → Type} [Monad m] (group : Array Sibling) (src : String)
    (cut? : Sibling → Option String) (length : m String) : m (List String) := do
  let ranges := group.toList.map cut?
  let whole ← if ranges.any Option.isNone then do
      let size ← length
      pure s!"{src}[0,{size}]"
    else pure src
  return ranges.map (·.getD whole)

def Sibling.key (types : List String) :=
  "windows_" ++ "_".intercalate (types.map Identifier.component)

def Sibling.frame (types : List String) : Source.Signature :=
  let ins := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"src{i}",type := some ty,live := true}
  let outs := types.zipIdx.map fun (ty,i) =>
    Source.Field.slot {name := s!"dst{i}",type := some s!"{ty}@src{i}",live := false}
  {entry := ins ++ outs,ok := ⟨true,(List.range types.length).map fun i => s!"dst{i}"⟩,err := ⟨true,[]⟩}

end Vive.Surface.Frame
