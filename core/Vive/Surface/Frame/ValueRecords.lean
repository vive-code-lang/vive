-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Heads
import Vive.Source.Reachable

/-! A mixed module can define value products and physical records.
    Follow fields from the value declarations so an unrelated place
    retains its original layout. -/
namespace Vive.Surface.Frame
open Std (HashSet)

structure RecordChoices where
  nominal : Bool
  values : HashSet String := {}

def references (ts : Array Token) (names : HashSet String) (tags : Thunk (Option (HashSet String)))
    (site : TypeSite) (i : Nat) : List String :=
  visitTypes ts names tags site (fun name xs => .yield (name::xs)) [] i 0

def RecordQuery.roots (q : RecordQuery) (ts : Array Token) (tags : Thunk (Option (HashSet String))) : List String :=
  match q.owner? with
  | none => references ts q.names tags q.site q.first
  | some n => if usesType ts q.names tags q.site q.first 0 then [n] else []

def recordChildren (ts : Array Token) (names : DataNames) (tags : Thunk (Option (HashSet String)))
    (start : Nat) : Option (String × List String) := do
  let i := headPosition ts start
  guard (ts[i]!.text == "record")
  let name := (ts[i+1]?.map (·.text)).getD ""
  return (name,references ts names.records tags .field (i+2))

/-- Select the reachable value records once, independently of their
    declaration order. Pure place modules need no field graph. -/
def recordChoices (ts : Array Token) : RecordChoices :=
  let heads := indexHeads ts
  let scalar := heads.any (valueTypeHead ts)
  let names := Thunk.mk fun _ => heads.foldl (addDataName ts scalar) {}
  let tags := Thunk.mk fun _ => knownTags? ts
  let roots := heads.toList.flatMap fun start =>
    ((recordQuery? ts scalar names start).map (·.roots ts tags)).getD []
  if roots.isEmpty then {nominal := scalar} else
    let fields := heads.toList.filterMap (recordChildren ts names.get tags)
    ⟨scalar,Source.Reachable.visit (.ofList fields) {} roots⟩

/-- Only a bare record can have either layout. Markers, resources,
    type parameters and place-only fields keep their physical meaning. -/
def placeItem (ts : Array Token) (start : Nat) (records : Thunk RecordChoices) : Bool :=
  let i := headPosition ts start
  if ts[i]!.text == "record" && ts[i+2]?.any (·.text == "{") then
    let selected := records.get.values.contains ts[i+1]!.text
    placeHead ts start (records.get.nominal || selected) true
      (fun n => Core.reservedTypeName n && (!sharedField n || !selected))
  else placeDeclaration ts start

end Vive.Surface.Frame
