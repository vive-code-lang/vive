-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Shared.Frame
import Vive.C.Scalar.Definitions

/-!
# Execution with shared C pointer targets

The active frame and its callers use one store. A suspended caller
keeps its address map and its two continuations. Each assignment in
the callee goes directly to the addressed object. On return, the
caller resumes in the surviving region of the same store.
-/
namespace Vive.C.Scalar.Shared

structure Saved (B : Type := Block) where
  caller : Worker B
  frame : Frame
  site : Invocation

inductive State (B : Type := Block) where
  | running (w : Worker B) (frame : Frame) (current : Exit) (stack : List (Saved B))
  | returned (flag : Bool) (heap : Store)
  | undefined

def Frame.project (f : Frame) (current : Exit) : Exit := { current with store := f.view current.store }

def State.view (state : State B) (home : Frame := Frame.root 0) : Status := match state with
  | .running _ frame current _ => .running (frame.project current)
  | .returned ok heap => .returned ok (home.view heap)
  | .undefined => .undefined

def enterWith (callee : Option (Worker B)) (site : Invocation) (w : Worker B)
    (parent : Frame) (heap : Store) (stack : List (Saved B)) : State B :=
  match callee with
  | none => .undefined
  | some callee =>
    match parent.acquire site w.address callee.params (callee.storage []) heap with
    | none => .undefined
    | some heap =>
      let child := parent.nest site w.address callee.vars.length
      .running callee child ⟨callee.entry,heap⟩ (⟨w,parent,site⟩ :: stack)

def finish (flag : Bool) (heap : Store) : List (Saved B) → State B
  | [] => .returned flag heap
  | h :: rest => .running h.caller h.frame ⟨h.site.exit flag,h.frame.release heap⟩ rest

def step (read : Worker.Resolver) (w : Worker) (frame : Frame) (current : Exit)
    (stack : List Saved) (ops : Helpers := .specified) : State :=
  match w.fetch current.label with
  | some (.call site) => enterWith (read site.symbol) site w frame current.store stack
  | some (.ret flag) => finish flag current.store stack
  | some (.transfer code) =>
    match code.exec (frame.resolve w.address) current.store ops with
    | none => .undefined
    | some next => .running w frame next stack
  | none => .undefined

def run (read : Worker.Resolver) (fuel : Nat) (state : State) (ops : Helpers := .specified) : State :=
  match fuel,state with
  | n+1,.running w frame current stack => run read n (step read w frame current stack ops) ops
  | _,s => s

def initial (w : Worker B) (heap : Store) : State B :=
  .running w (Frame.root w.vars.length) ⟨w.entry,heap⟩ []

def start (read : Worker.Resolver) (symbol : String) (heap : Store) : State :=
  match read symbol with
  | none => .undefined
  | some w => initial w heap

def call (texts : List String) (symbol : String) (fuel : Nat) (heap : Store) (ops : Helpers := .specified) :=
  run (Worker.resolve texts) fuel (start (Worker.resolve texts) symbol heap) ops

def inUnit (texts : List String) (w : Worker) (fuel : Nat) (heap : Store)
    (read := Worker.resolve texts) : Status := (run read fuel (initial w heap)).view

end Vive.C.Scalar.Shared
