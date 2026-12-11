-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Core.Typing
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Link
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
import Vive.Compiler.Correspondence.Marked.Report

namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core
open JsonOutput (Value encode)

private def proved (both : Bool) : Value :=
  let direction := if both then "equivalence" else "referenceToSource"
  let extra := if both then
    ["Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.emits_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.tree_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.history_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.request_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.interruptions",
     "ViveProofs.Ownership.Divergence.lexical_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.prefix_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.located",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Family.relink_iff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Family.comparison",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Difference.location",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.deterministic",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Certificate.projection",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.exhaustive_passes",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.granted_value",
     "Vive.Compiler.Correspondence.Marked.compareTextRun",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.canonical_handoff",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.visits",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Joins.join",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Progress.Counter.decreases",
     "Vive.Compiler.Correspondence.Lexical.Owned.Exact.Member.locate"] else []
  let result := if both then
    "A finite lexical result or refusal exists exactly when the selected Reference worker returns the same outcome, every declared result lane, current nominal view and edit grants, final memory and provider state"
    else "Each ordinary serial Reference return has a lexical source derivation with the same outcome, prescribed result values, final memory and provider state"
  let tree := if both then ["The complete public response tree agrees, including the request, public reply, intermediate memory and provider state at each resumption, recursively through retained helpers",
    "A prepared request agrees on prior public replies, target, arguments and current state. A prefix can descend into a retained invocation with its caller suspended",
    "A blocked prefix agrees on its request and final states. Each explicit fault originates in an opaque local worker, preserves its diagnostic and host state and releases the saved caller frames in the exact order of the pending lexical calls",
    "The lexical protocol admits an infinite execution exactly when the invocation has an infinite serial Reference instruction stream. Opaque local workers supply their own divergence at the prepared inputs",
    "A graph checked against the same lexical program replays this tree exactly when it supplies its opaque transitions at the recorded inputs. A single-valued native oracle gives a unique completed tree"] else []
  let proof := ProofReport.proved
    (extra ++ ["Vive.Compiler.Correspondence.Lexical.Owned.Certificate.backward",
     "Vive.Compiler.Correspondence.Lexical.Owned.program_authored",
     "Vive.Compiler.Correspondence.Lexical.Owned.Family.threads",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.answer",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.sequence",
     "Vive.Compiler.Correspondence.Lexical.Owned.Effects.textDecision"])
    ([result] ++ tree ++ [
     "Every selected authored value helper has its own lexical derivation, recursively, with its actual arguments. The branch and cleanup decisions follow its replies",
     "A direct release applies the resource’s disposal to the current memory. Removing a temporary word or borrowed byte view preserves the memory",
     "Calls across the source boundary use the actual transition of a selected Core worker or native provider"])
    ["Retained resolved value declarations, their layouts and provider signatures",
     "Inputs have the declared shapes and entry occupancy. Native replies meet their declared exit and payload contracts"]
  ProofReport.withField proof "direction" (encode direction)

private def hostInputs (p : Checked) :=
  p.procs.any fun q => q.decl.args.any fun a => a.ty matches .host _

def fallback (catalog : Catalog) (graph : Checked) (named : Selection.Names) (q : CheckedProc)
    (types : Typing.CheckResult graph q.decl.name) (original : String) : Value :=
  match certifyProgram catalog graph named q.decl.name types with
  | .ok cert => proved (Exact.upgrade cert).isOk
  | .error why =>
    let reason := if hostInputs graph || Marked.hasOwners catalog named graph then why else original
    ProofReport.unsupportedAt q.decl.name (some q.decl) none reason

end Vive.Compiler.Correspondence.Lexical.Owned

