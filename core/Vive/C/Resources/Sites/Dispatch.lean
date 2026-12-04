-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Sites.Parser
import Vive.C.Export
import Vive.C.Resources.Aligned.Trace
import Vive.C.Resources.Runs.Store
import Vive.C.Resources.Threaded.Execution
import Vive.C.Mapped.Owners.Runtime

/-! Invoke the linked release operation chosen for a C type. Each
method records the final payload and the ordered disposal log.
An object method also retains its physical deallocation tuples. -/
namespace Vive.C.Resources.Sites

open Mapped.Owners (Ledger)

inductive Mode where
  | ordinary
  | walk (symbol : String) (frame : Threaded.Frame) (depth : Nat)
  | object (header : String) (profile : Aligned.Profile) (abi : Aligned.Layout) (saved : Aligned.Pointers)
  | runs (order : Metadata.Order) (mem : Runs.Backing)

structure Disposal where
  payload : Payload
  trace : Trace
  receipts : Option (List Aligned.Step)
  deriving Repr

def basic (out : Payload × Trace) := Disposal.mk out.1 out.2 none

def adjusted (out : Payload × List Aligned.Step) := Disposal.mk out.1 (out.2.map Aligned.Step.item) (some out.2)

def interpret (mode : Mode) (header alias symbol : String) (ds : List String) (x : Payload) : Option Disposal :=
  match mode with
  | .ordinary => do
    let store ← Header.read header
    let plan ← (Resources.read ds).plan alias symbol
    return basic (← plan.runBy store.link x)
  | .walk walker f n => (Threaded.run ds header f ⟨walker,alias,symbol⟩ n x).map basic
  | .object text p layout m => (Aligned.steps p layout m ds text alias symbol x).map adjusted
  | .runs order m => (Runs.steps header (Resources.read ds) order m alias symbol x).map basic

def Disposal.ledger (p : Disposal) (api : Mapped.Owners.Helpers) (book : Ledger) :=
  match p.receipts with
  | none => Trace.replay api book p.trace
  | some xs => Aligned.enact api book xs

structure Transition where
  destination : Scalar.Place
  next : String
  release : Disposal
  book : Ledger

abbrev Cells := Scalar.Place → Option Payload

def execute (out : TranslationUnit) (profile : Service.Profile) (signature pc alias : String)
    (header : String) (mode : Mode) (cells : Cells) (book : Ledger) : Option Transition := do
  let call ← WorkerSource.readAt parse out.definitions profile signature pc
  let h ← Mapped.Owners.Runtime.Parser.library profile.observe header
  let d ← interpret mode header alias call.symbol out.declarations (← cells call.place)
  return ⟨call.place,call.next,d,← d.ledger h.link book⟩

end Vive.C.Resources.Sites
