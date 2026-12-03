-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Reader
import Vive.Compiler.Correspondence.Marked.Report

namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core
open JsonOutput (Value encode)

private def proved : Value :=
  let proof := ProofReport.proved
    ["Vive.Compiler.Correspondence.Lexical.Owned.Certificate.backward",
     "Vive.Compiler.Correspondence.Lexical.Owned.program_authored",
     "Vive.Compiler.Correspondence.Lexical.Owned.Family.threads",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.answer",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.sequence",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.textDecision"]
    ["Each ordinary serial Reference return has a lexical source derivation with the same outcome, prescribed result values, final memory and provider state",
     "Every selected authored value helper has its own lexical derivation, recursively, with its actual arguments. The branch and cleanup decisions follow its replies",
     "A direct release applies the resource’s disposal to the current memory. Removing a temporary word preserves the memory",
     "Calls across the source boundary use the actual transition of a selected Core worker or native provider"]
    ["Retained resolved value declarations, their layouts and provider signatures",
     "Inputs have the declared shapes and entry occupancy. Native replies meet their declared exit and payload contracts"]
  ProofReport.withField proof "direction" (encode "referenceToSource")

private def hostInputs (p : Checked) :=
  p.procs.any fun q => q.decl.args.any fun a => a.ty matches .host _

def fallback (catalog : Catalog) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (types : ProofReport.TypeProof graph q.decl.name) (original : String) : Value :=
  if hostInputs graph || Marked.hasOwners catalog named graph then
    match certifyProgram catalog graph named q.decl.name types with
    | .ok _ => proved
    | .error why => ProofReport.unsupportedAt q.decl.name (some q.decl) none why
  else ProofReport.unsupportedAt q.decl.name (some q.decl) none original

end Vive.Compiler.Correspondence.Lexical.Owned

