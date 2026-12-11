-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Program
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Adapter.Transfer

/-!
# Calling a worker from a positional C wrapper

The wrapper's argument objects and its staged result occupy the
first positions. The pointer formals address these cells. A value
formal gets a fresh initialized object, and the callee's private
locals follow. Returning releases the worker's automatic storage
before the wrapper reads its result local.
-/
namespace Vive.C.Scalar.Shared

def byPointer (w : Worker B) (i : Nat) := (w.params[i]?).any Variable.pointer

def entryFrame (w : Worker B) : Frame where
  limit := w.params.length + w.vars.length
  slot i := if byPointer w i then i else w.params.length + i

def entryStore (w : Worker B) (values : Store) : Store := fun k =>
  if k < w.params.length then values k
  else
    let i := k - w.params.length
    if byPointer w i then none else values i

def activate (w : Worker B) (values : Store) : State B :=
  .running w (entryFrame w) ⟨w.entry,entryStore w values⟩ []

def leave (w : Worker B) (state : State B) : Status :=
  match state with
  | .returned ok heap => .returned ok ((Frame.root w.params.length).release heap)
  | s => s.view

def work (texts : List String) (w : Worker) (fuel : Nat) (values : Store) (read := Worker.resolve texts) :=
  leave w (run read fuel (activate w values))

def invoke (a : Adapter) (w : Worker) (xs : List Int) (dst : Nat) (caller : Store)
    (fuel : Nat) (texts : List String := []) (read := Worker.resolve texts) : Status :=
  match a.start w xs caller with
  | .error status => status
  | .ok values => a.finish dst caller (work texts w fuel values read)

def runExport (wrapper worker : String) (xs : List Int) (dest : Nat) (caller : Store) (fuel : Nat)
    (texts : List String := []) (read := Parser.parseWorker) : Status :=
  match Parser.parseAdapter wrapper, read worker with
  | some a, some w => invoke a w xs dest caller fuel texts (Worker.resolveWith read texts)
  | _, _ => .undefined

end Vive.C.Scalar.Shared
