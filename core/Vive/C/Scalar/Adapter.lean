-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Adapter.Transfer
import Vive.C.Scalar.Program

/-! Run a public wrapper and its worker in the scalar C machine.
    `runExport` reads both definitions and executes the staged call. -/
namespace Vive.C.Scalar

/-- Execute one modeled wrapper call. Inputs are the mathematical values
    of its C parameters after argument conversion. Fuel counts worker blocks. -/
def Adapter.invoke (a : Adapter) (w : Worker) (xs : List Int) (dest : Nat) (caller : Store) (fuel : Nat)
    (texts : List String := []) (read := Worker.resolve texts) : Status :=
  match a.start w xs caller with
  | .error status => status
  | .ok initial => a.finish dest caller (Program.inUnit texts w fuel initial read)

def runExport (wrapper worker : String) (xs : List Int) (dest : Nat) (caller : Store) (fuel : Nat)
    (texts : List String := []) (read := Parser.parseWorker) : Status :=
  match Parser.parseAdapter wrapper, read worker with
  | some a, some w => a.invoke w xs dest caller fuel texts (Worker.resolveWith read texts)
  | _, _ => .undefined

end Vive.C.Scalar
