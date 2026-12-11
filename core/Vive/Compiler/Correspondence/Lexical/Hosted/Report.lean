-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Hosted.Occupancy
import Vive.Compiler.Correspondence.Lexical.Services.Verifier
import Vive.Compiler.ProofReport.Claims

/-! A native call can produce an arbitrary host effect with the
    declared word frame. Report the stateful equivalence under
    that explicit contract. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

def HostFrame.report (catalog : Catalog) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Option JsonOutput.Value := do
  guard (graph.procs.any fun w => (identify w.decl).isSome)
  let _ ← (Borrowed.certifyClient catalog input graph named q.decl.name true).toOption
  let report := ProofReport.proved
    ["Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.hosted_iff",
     "Vive.Compiler.Correspondence.Lexical.HostFrame.conforms_of_supplies"]
    ["Each finite source outcome agrees with the selected Reference execution, including all result lanes, memory and host state",
     "Native invocations use the declared external symbol, ordered word arguments and vacant output positions. Each ordinary exit supplies its declared live words",
     "Each reply is observed before evaluation continues. A later refusal retains the preceding effects. An observation log can be included in the host state"]
    ["Resolved lexical client bodies and named provider statements",
     "Initial words and views with declared storage media and vacant outputs",
     "Native replies meet the word occupancy and carrier declarations on their selected exits"]
  return ProofReport.withField report "direction" (JsonOutput.encode "equivalence")

end Vive.Compiler.Correspondence.Lexical
