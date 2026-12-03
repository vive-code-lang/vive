-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Definitions

/-! Small-step execution of the actual scalar C function definitions
    in a translation unit, with calls and a stack of suspended frames.
    A step is one labeled block, including a call or a return. -/
namespace Vive.C.Scalar.Program

structure Saved where
  caller : Worker
  store : Store
  site : Invocation

inductive State where
  | running (frame : Worker) (current : Exit) (stack : List Saved)
  | returned (flag : Bool) (store : Store)
  | undefined

def enter (texts : List String) (site : Invocation) (w : Worker) (store : Store) (stack : List Saved) : State :=
  match Worker.resolve texts site.symbol with
  | none => .undefined
  | some callee =>
    match site.enter callee.params (callee.storage []) w.address store with
    | none => .undefined
    | some localStore => .running callee ⟨callee.entry,localStore⟩ (⟨w,store,site⟩ :: stack)

def finish (flag : Bool) (store : Store) : List Saved → State
  | [] => .returned flag store
  | caller :: rest =>
    let out := caller.site.restore caller.caller.address caller.store store
    .running caller.caller ⟨caller.site.exit flag,out⟩ rest

def step (texts : List String) (w : Worker) (current : Exit) (stack : List Saved)
    (helpers : Helpers := .specified) : State :=
  match w.fetch current.label with
  | some (.call site) => enter texts site w current.store stack
  | some (.ret flag) => finish flag current.store stack
  | some (.transfer f) =>
    match f.exec w.address current.store helpers with
    | none => .undefined
    | some out => .running w out stack
  | none => .undefined

def run (texts : List String) (fuel : Nat) (state : State) (helpers : Helpers := .specified) : State :=
  match fuel, state with
  | n+1,.running w current stack => run texts n (step texts w current stack helpers) helpers
  | _,s => s

def start (texts : List String) (symbol : String) (store : Store) : State :=
  match Worker.resolve texts symbol with
  | none => .undefined
  | some w => .running w ⟨w.entry,store⟩ []

def invoke (texts : List String) (symbol : String) (fuel : Nat) (store : Store) (helpers : Helpers := .specified) :=
  run texts fuel (start texts symbol store) helpers

/-- Status observed by a public caller. A continuing state exposes
    the active label and its objects, including inside a nested call. -/
def State.view : State → Status
  | .running _ current _ => .running current
  | .returned ok store => .returned ok store
  | .undefined => .undefined

def inUnit (texts : List String) (w : Worker) (fuel : Nat) (store : Store) : Status :=
  (run texts fuel (.running w ⟨w.entry,store⟩ [])).view

end Vive.C.Scalar.Program
