-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Source.Syntax
import Vive.Surface.Types

namespace Vive.Surface.CallPlan

inductive Mode where
  | inline | shared | auto
  deriving BEq, Inhabited, Repr

def Mode.parse : String → Option Mode
  | "inline" => some .inline | "shared" => some .shared | "auto" => some .auto | _ => none

def Mode.spelling : Mode → String
  | .inline => "inline" | .shared => "shared" | .auto => "auto"

/-- Use shared frames when expanding inline would clone too much code. -/
def expansions := 128
def frameSlots := 256
def instructions := 8192

abbrev Calls := Std.HashMap String (Array String)

/-- The checker records one resolved target at every expression site. The call graph
    used by type/effect admission deduplicates identical edges, while planning needs
    a count for each occurrence in the authored body. -/
def occurrences (f : CheckedFunction) : Array String :=
  match f.decl.value with
  | .function {body := .framed _ lines,..} => lines.flatMap (fun l => (Source.Targets.names l.words).toArray)
  | .function {body := .forwarding target _,..} => #[target.text]
  | _ => f.exprs.fold (init := #[]) fun a _ info =>
    match info.call with | some (.procedure n) => a.push n | _ => a

structure Reachability where
  recursive : Bool := false
  /-- Postorder makes a child's count available to every parent in a DAG. -/
  order : Array String := #[]
  counts : Std.HashMap String Nat := {}
  uses : Std.HashMap String Nat := {}
  deriving Inhabited

/-- Count call sites, including repeated occurrences of the same callee. Skip external
    calls. A loop body contributes once, irrespective of its runtime trip count.
    A back edge requires shared frames. Saturation propagates to the root in
    postorder, even when several paths reach the same recursive component. -/
def analyze (calls : Calls) (entry : String) : Reachability := Id.run do
  let mut result : Reachability := {}
  let mut stack := [(entry,false)]
  let mut active : Std.HashSet String := {}
  while !stack.isEmpty do
    let (name,leaving) := stack.head!
    stack := stack.tail!
    if result.counts.contains name then continue
    if leaving then
      let mut total := 1
      for child in calls.getD name #[] do
        if calls.contains child then
          let count := result.counts.getD child (expansions+1)
          total := min (expansions+1) (total+count)
          result := {result with uses := result.uses.alter child fun n => some (n.getD 0+1)}
      active := active.erase name
      result := {result with order := result.order.push name, counts := result.counts.insert name total}
    else
      if active.contains name then
        result := {result with recursive := true}
        continue
      active := active.insert name
      stack := (name,true)::stack
      for child in calls.getD name #[] do
        if calls.contains child && !result.counts.contains child then stack := (child,false)::stack
  return result

def Reachability.foldLeaf (r : Reachability) (name : String) : Bool :=
  r.uses.getD name 0 == 1 && r.counts.getD name 0 == 1

end Vive.Surface.CallPlan
