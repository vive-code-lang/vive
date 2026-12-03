-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.WordVector.Edit.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def vectorReadClaim : WordVector.Read.Query → String × String
  | .len => ("S-LIBRARY-023","Returns Ok with the length of the live prefix")
  | .capacity => ("S-LIBRARY-025","Returns Ok with backing capacity, including spare cells")
  | .isEmpty => ("S-LIBRARY-027","Returns Ok(true) exactly when the live prefix is empty")
  | .get => ("S-LIBRARY-026","Returns Ok with the word at the requested index, or Err(0) outside the live prefix")
  | .find => ("S-LIBRARY-027","Returns Found with the first matching index, or Missing if the key never occurs")
  | .contains => ("S-LIBRARY-027","Returns Ok(true) exactly when the key occurs in the live prefix")

private def vectorAssumptions :=
  ["A word vector with live length ≤ backing capacity < 2^64, word scalar inputs and fresh outputs"]

private def vectorRead (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Read.Query.all do
    if let some d := WordVector.Read.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordVector."
      let (rule,meaning) := vectorReadClaim q
      let search := if q = .find ∨ q = .contains then ["Find.Certificate.finds","Buffer.first","Buffer.contains"] else []
      let spec := proved (("Read.Certificate.read" :: search).map (ns ++ ·))
        [meaning,"Preserves the vector view, scalar snapshots and the entire memory, including allocation counters"]
        vectorAssumptions
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per earlier word"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorEditClaim : WordVector.Edit.Operation → String × String
  | .pop => ("S-LIBRARY-023","Removes and returns the final word, or refuses when the live prefix is empty")
  | .replace => ("S-LIBRARY-031","Returns the displaced word and changes exactly the selected slot")
  | .swap => ("S-LIBRARY-039","Exchanges the two selected words. An invalid index refuses before mutation")
  | .swapRemove => ("S-LIBRARY-028","Returns the indexed word and fills its location from the final word of the original vector")
  | .release => ("S-LIBRARY-023","Consumes all live elements and releases the backing, returning Ok(0)")

private def vectorEdit (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Edit.Operation.all do
    if let some d := WordVector.Edit.certify? p proc q then
      let (rule,meaning) := vectorEditClaim q
      let extra := if q = .release then ["Subtracts the backing capacity from held memory and preserves all other memory"]
        else ["Retains a valid owner with the same capacity, any scalar arguments and the entire memory",
              "Refusal returns Err(0) with the exact original owner"]
      let spec := proved ["Vive.Core.Reference.Library.WordVector.Edit.Certificate.edits",
        "Vive.Core.Reference.Library.WordVector.Edit.Operation.updated"] (meaning :: extra) vectorAssumptions
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per live word"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

def vector? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.buf .word)) => vectorRead p proc
  | some (Ty.buf .word) => vectorEdit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
