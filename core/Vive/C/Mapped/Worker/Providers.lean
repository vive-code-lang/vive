-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Execution
import Vive.C.Scalar.Foreign.Service
import Vive.C.Scalar.DefinitionIndex
import Vive.C.TranslationUnit

/-! A C caller can retain its private resource structs while invoking
an external word adapter. Resolve the adapter and its stages in the
same unit as the caller. Its synchronous response determines the
updated scalar cells and the next edge. -/
namespace Vive.C.Mapped.Body.Providers
open Scalar.Foreign (Handler Service Query Reply BlockEffect Dispatch)

structure Program where
  workers : Body.Unit
  definitions : List String
  adapters : Scalar.DefinitionIndex Scalar.Foreign.Parser.read definitions

def link (u : TranslationUnit) (workers : Body.Unit) : Program :=
  ⟨workers,u.definitions,Scalar.DefinitionIndex.prepare _ _⟩

def program (u : TranslationUnit) := link u (parseUnit u.definitions (products u.declarations))

def parameters (h : Handler) := h.params.zipIdx.map fun (v,i) => Variable.mk i v.name .word v.pointer

def fixed (h : Handler) (i : Nat) := ((h.writes true).lookup i).isNone && ((h.writes false).lookup i).isNone

/-- Private uint64_t parameters passed to the adapter, including the
uninitialized objects used as output stages. -/
def storage (s : Cells) : Scalar.Store := fun i => some ⟨.u64,(s i).bind payload,true⟩

def resume (w : Function) (call : Invocation) (cells : Cells) (stack : List Saved) (ok : Bool)
    (out : Option Scalar.Store) : State :=
  match out with
  | none => .undefined
  | some values =>
    .running w ⟨if ok then call.yes else call.no,call.restore cells (recover (call.passed cells) values)⟩ stack

def offer (p : Program) (w : Function) (at_ : Point) (stack : List Saved) : Option (Query State) := do
  let .call call ← w.fetch at_.label | none
  guard (find p.workers call.symbol).isNone
  let h ← p.adapters.get (·.name) call.symbol
  guard (h.params.all (·.ty == .u64) && decide (call.params (parameters h) ∧ call.ready at_.cells))
  let req ← h.request (storage (call.passed at_.cells))
  return ⟨req.symbol,req.arguments,fun reply => resume w call at_.cells stack reply.ok (req.release reply)⟩

def effect (p : Program) (m : Space) (w : Function) (at_ : Point) (stack : List Saved)
    (helpers : Scalar.Helpers := .specified) : BlockEffect State :=
  match Body.step m p.workers w at_ stack helpers with
  | .undefined =>
    match offer p w at_ stack with
    | none => .pure .undefined
    | some q => .query q
  | s => .pure s

def dispatch (p : Program) (m : Space) (helpers : Scalar.Helpers := .specified) : Dispatch State
  | .running w pt stack => some (effect p m w pt stack helpers)
  | _ => none

def Program.run (p : Program) (m : Space) (service : Service σ) (symbol : String) (cells : Cells)
    (host : σ) (fuel : Nat) (helpers : Scalar.Helpers := .specified) :=
  Scalar.Foreign.drive (dispatch p m helpers) service fuel (start p.workers symbol cells,host)

def invoke (u : TranslationUnit) (m : Space) (service : Service σ) (symbol : String) (cells : Cells)
    (host : σ) (fuel : Nat) (helpers : Scalar.Helpers := .specified) :=
  (program u).run m service symbol cells host fuel helpers

end Vive.C.Mapped.Body.Providers
