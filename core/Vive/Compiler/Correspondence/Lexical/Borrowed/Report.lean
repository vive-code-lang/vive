-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Hosted.Report

/-! Some selected package workers rely on their caller to establish
    the declared input ranges. The theorem exposes that requirement
    at the root and validates it at each nested call. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core

def Borrowed.nominalReport (catalog : Catalog) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Option JsonOutput.Value := do
  let format := (Borrowed.plans catalog q.decl.name).encoding
  let _ ← (Borrowed.certifyClient catalog input graph named q.decl.name (nominal := true) (encoding := format)).toOption
  if format matches .split _ then
    let report := ProofReport.proved
      ["Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.projected_iff",
       "Vive.Compiler.Correspondence.Lexical.Split.tag",
       "Vive.Compiler.Correspondence.Lexical.Encoding.unique"]
      ["Each finite result of the resolved lexical body agrees with the selected worker and its complete final memory",
       "The ordinary exit identifies the declared constructor. Its prepared payload places, in field order, reconstruct the full logical packet with its tag and inactive padding. Unused output places are vacant",
       "Callers re-establish the callee's required input shapes and recover its projected results"]
      ["Retained lexical declarations, projection clauses and named provider statements",
       "Initial words satisfying the root's nominal parameter shapes, views with declared storage media and vacant outputs"]
    return ProofReport.withField report "direction" (JsonOutput.encode "equivalence")
  let report := ProofReport.proved
    ["Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.nominal_iff",
     "Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.nominal_backward",
     "Vive.Compiler.Correspondence.Lexical.Borrowed.Certificate.nominal_locality",
     "Vive.Compiler.Correspondence.Lexical.Borrowed.Declaration.bound_iff"]
    ["Each finite lexical result or refusal is possible exactly when the selected worker returns it with the same final memory",
     "The root receives values satisfying its declared input shapes. Each nested call establishes the callee's required input shapes",
     "Every borrowed descriptor is restored on return. The result depends only on readable inputs, with writes confined to editable inputs"]
    ["Retained lexical declarations and named provider statements",
     "Initial words satisfying the root's nominal parameter shapes, views with the declared storage media and vacant outputs"]
  return ProofReport.withField report "direction" (JsonOutput.encode "equivalence")

end Vive.Compiler.Correspondence.Lexical
