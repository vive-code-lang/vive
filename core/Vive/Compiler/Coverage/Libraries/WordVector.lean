-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordVector.Read.Reader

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

def vector? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.buf .word)) => vectorRead p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
