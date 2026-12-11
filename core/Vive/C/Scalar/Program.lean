-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Invocation
import Vive.C.Scalar.Definitions

/-! Small-step execution of the actual scalar C function definitions
    in a translation unit, with calls and a stack of suspended frames.
    A step is one labeled block, including a call or a return. -/
namespace Vive.C.Scalar.Program

structure Saved (B : Type := Block) where
  caller : Worker B
  store : Store
  site : Invocation

inductive State (B : Type := Block) where
  | running (frame : Worker B) (current : Exit) (stack : List (Saved B))
  | returned (flag : Bool) (store : Store)
  | undefined

abbrev enterWith (callee : Option (Worker B)) (site : Invocation) (w : Worker B) (store : Store)
    (stack : List (Saved B)) (supply : ArgumentReader := Invocation.transferred) : State B :=
  match callee with
  | none => .undefined
  | some callee =>
    match site.enter callee.params (callee.storage []) w.address store supply with
    | none => .undefined
    | some localStore => .running callee ⟨callee.entry,localStore⟩ (⟨w,store,site⟩ :: stack)

def enter (texts : List String) (site : Invocation) (w : Worker) (store : Store) (stack : List Saved)
    (resolve : Worker.Resolver := Worker.resolve texts) : State :=
  enterWith (resolve site.symbol) site w store stack

def finish (flag : Bool) (store : Store) : List (Saved B) → State B
  | [] => .returned flag store
  | caller :: rest =>
    let out := caller.site.restore caller.caller.address caller.store store
    .running caller.caller ⟨caller.site.exit flag,out⟩ rest

def step (texts : List String) (w : Worker) (current : Exit) (stack : List Saved)
    (helpers : Helpers := .specified)
    (resolve : Worker.Resolver := Worker.resolve texts) : State :=
  match w.fetch current.label with
  | some (.call site) => enter texts site w current.store stack resolve
  | some (.ret flag) => finish flag current.store stack
  | some (.transfer f) =>
    match f.exec w.address current.store helpers with
    | none => .undefined
    | some out => .running w out stack
  | none => .undefined

def run (texts : List String) (fuel : Nat) (state : State) (helpers : Helpers := .specified)
    (resolve : Worker.Resolver := Worker.resolve texts) : State :=
  match fuel, state with
  | n+1,.running w current stack => run texts n (step texts w current stack helpers resolve) helpers resolve
  | _,s => s

def start (texts : List String) (symbol : String) (store : Store) (resolve : Worker.Resolver := Worker.resolve texts) : State :=
  match resolve symbol with
  | none => .undefined
  | some w => .running w ⟨w.entry,store⟩ []

def invoke (texts : List String) (symbol : String) (fuel : Nat) (store : Store) (helpers : Helpers := .specified) :=
  run texts fuel (start texts symbol store) helpers

/-- Status observed by a public caller. A continuing state exposes
    the active label and its objects, including inside a nested call. -/
def State.view : State B → Status
  | .running _ current _ => .running current
  | .returned ok store => .returned ok store
  | .undefined => .undefined

def inUnit (texts : List String) (w : Worker) (fuel : Nat) (store : Store)
    (resolve := Worker.resolve texts) : Status :=
  (run texts fuel (.running w ⟨w.entry,store⟩ []) .specified resolve).view

end Vive.C.Scalar.Program
