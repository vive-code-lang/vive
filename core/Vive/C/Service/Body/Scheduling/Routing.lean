-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Labels

/-!
# Selecting a thread in nested native scopes

A selector bit chooses between two live parallel peers. The next bit
selects within the chosen subtree. Serial execution always finishes
the left side first. The joining thread waits for both return codes.
-/
namespace Vive.C.Service.Body.Scheduling

open Vive.C.Service.Banks (Pair)
open Vive.C.Service.Banks.Calling (Start)

private def Scope.replace (scope : Scope) (right : Bool) (peer child : Task) : Task :=
  if right then .joined scope peer child else .joined scope child peer

def initialChild (defs : Definitions) (started : Bool) (scope : Scope) (w : World) (right : Bool)
    (peer : Task) : Effect (Option Turn) :=
  match scope.enter defs w right peer with
  | none => .fixed none
  | some (scope,child) =>
    let put := fun (task,w) => Turn.move (scope.replace right peer task,w)
    match scope.granularity with
    | .effect => .fixed (some (put (bootAt .effect child)))
    | .label => (active .label defs started child).map <| Option.map fun turn => put (turn.apply (boot child))

def visit (defs : Definitions) (tick : Nat) (started : Bool) (w : World) : Task → Effect (Option Turn)
  | .active t g => active g defs started (t.activate w)
  | .part t b => label .effect defs started (t.activate w) b
  | .blocked t op g => request g defs (t.activate w) op true
  | .queued => .fixed none
  | .done .. | .exit .. => .fixed (some .still)
  | .joined s l r =>
    match l,r with
    | .exit code,_ | _,.exit code => .fixed (some (.move (.exit code,w)))
    | .done x ls,.done y rs => .fixed (some (.move (.active (s.resume x ls y rs) s.granularity,w)))
    | _,_ =>
      let place (right peer) := Option.map (Turn.place (s.replace right peer))
      if s.pickLeft l r tick then
        match l with
        | .queued => initialChild defs started s w false r
        | _ => (visit defs (tick/2) started w l).map (place false r)
      else
        match r with
        | .queued => initialChild defs started s w true l
        | _ => (visit defs (tick/2) started w r).map (place true l)

def step (defs : Definitions) (tick : Nat) (started : Bool) (s : State) : Effect (Option State) :=
  (visit defs tick started s.2 s.1).map (Option.map (Turn.apply s))

def result (size : Nat) : State → Option Worker
  | (.done code _,w) => some (w.output size code)
  | _ => none

def driver (defs : Definitions) (choose : Nat → Nat × Bool) (g : Granularity := .label) : Driver State where
  start input := (defs.start input).map (bootAt g)
  next i s := if s.1.stopped then none else some (step defs (choose i).1 (choose i).2 s)
  result := result
  terminal := by
    intro count state
    rcases state with ⟨task,w⟩
    cases task <;> simp [result,Task.stopped]

def stock (defs : Definitions) : Driver State := driver defs (fun i => (i,true))

end Vive.C.Service.Body.Scheduling
