-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Library
import Vive.Compiler.Correspondence.Lexical.Hosted.Report

/-! Report the compositional result for lexical bodies that call
    independently interpreted labelled declarations. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

def Borrowed.libraryReport (catalog : Catalog) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Option JsonOutput.Value := do
  let _ ← (Borrowed.certifyLibrary catalog input graph named q.decl.name).toOption
  let report := ProofReport.proved
    ["Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.evaluate_iff",
     "Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.backward",
     "Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.locality",
     "Vive.Compiler.Correspondence.Lexical.Labels.validate"]
    ["The independent lexical evaluator and selected worker agree on every finite result or refusal and the final memory",
     "Supplied calls follow their declared labelled bodies. Each backedge binds the words read by its destination before the next assignment",
     "A returned provider frame supplies the status, carried inputs and active payload. The caller binds the constructor in declared field order",
     "Each view returns its original descriptor. Reads depend only on supplied views and writes stay in editable input regions"]
    ["Resolved lexical syntax and named statements of the supplied implementations",
     "Initial words and views with the declared storage media, vacant outputs and supplied Reference memory"]
  return ProofReport.withField report "direction" (JsonOutput.encode "equivalence")

end Vive.Compiler.Correspondence.Lexical
