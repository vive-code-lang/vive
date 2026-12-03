-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Search.Window.Adapter

namespace Vive.Compiler.Coverage
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def searchClaim : Search.Query → String
  | .bound .lower => "First index whose value is at least the key, or the length"
  | .bound .upper => "First index whose value exceeds the key, or the length"
  | .binary => "Success at the first match, or ordinary refusal carrying the insertion index"
  | .find => "Tag 0 at the first match, or tag 1 with the insertion index"
  | .bounds => "Tag 1 with the half-open range of all matches, or tag 0 with two equal insertion indexes"

private def report (rule name : String) (steps : Nat) (theorems claims assumptions : List String) :=
  let result := counted (proved theorems claims assumptions) [("maxReferenceInstructions",encode steps)]
  withField (withField result "rule" (encode rule)) "operation" (encode name)

private def search (p : Checked) (proc : CheckedProc) : Option Value := do
  let assumption := "A nondecreasing unsigned word span of length < 2^64 and a word key"
  let guarantees := ["Returns within the reported serial Reference instruction budget",
    "Input slots and memory are preserved. Indexes are relative to the selected view"]
  let ns := "Vive.Core.Reference.Library.Search."
  if let some _ := Search.kernel? proc then
    return report "S-LIBRARY-044" "search_bound" (8*64+9) [ns ++ "Kernel.executes",ns ++ "Side.boundary"]
      ("The loop returns the lower or upper insertion index within 8b + 9 instructions for length ≤ 2^b" :: guarantees)
      [assumption,"Threshold 1 (lower) or 2 (upper), followed by a vacant output"]
  if let some ⟨q,w⟩ := Search.Window.inspect? p proc then
    return report "S-LIBRARY-044" ("windowed " ++ q.name) w.steps
      [ns ++ "Window.Certificate.success", ns ++ "Window.Certificate.refused",
       ns ++ "Window.relative", ns ++ "Window.zero_width"]
      ([searchClaim q, "Both insertion indexes are zero for every valid empty window",
        "Reversed endpoints or an endpoint beyond the length refuse before any call or element access"] ++ guarantees)
      ["Parent span of length < 2^64, first, last and key in order, followed by vacant outputs",
       "Nondecreasing unsigned words within the selected half-open window"]
  let ⟨q,d⟩ ← Search.direct? p proc
  return report "S-LIBRARY-044" q.name d.steps [ns ++ "Direct.executes",ns ++ "member_iff"]
    (searchClaim q :: guarantees) [assumption,"Vacant output slots"]

/-- Functional specifications are identified by their checked effect
    on the public parameters, independent of the worker's spelling. -/
def librarySemantics (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.span => search p proc
  | _ => none
end Vive.Compiler.Coverage
