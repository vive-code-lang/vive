-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Search.Window.Adapter
import Vive.Core.Reference.Library.Bytes.Fill
import Vive.Core.Reference.Library.Bytes.Reverse
import Vive.Core.Reference.Library.Bytes.Order.Read

namespace Vive.Compiler.Coverage
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def searchClaim : Search.Query → String
  | .bound .lower => "First index whose value is at least the key, or the length"
  | .bound .upper => "First index whose value exceeds the key, or the length"
  | .binary => "Success at the first match, or ordinary refusal carrying the insertion index"
  | .find => "Tag 0 at the first match, or tag 1 with the insertion index"
  | .bounds => "Tag 1 with the half-open range of all matches, or tag 0 with two equal insertion indexes"

private def operation (rule name : String) (result : Value) :=
  withField (withField result "rule" (encode rule)) "operation" (encode name)

private def report (rule name : String) (steps : Nat) (theorems claims assumptions : List String) :=
  operation rule name (counted (proved theorems claims assumptions) [("maxReferenceInstructions",encode steps)])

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

private def byteEdit (proc : CheckedProc) : Option Value := do
  let ns := "Vive.Core.Reference.Library.Bytes."
  let common := ["Returns the length of the selected view, preserving every byte outside it and all other memory state"]
  let assumptions := ["Backed mutable byte view with length n < 2^64 and a vacant result slot"]
  let claim := fun (name cost : String) (theorems claims : List String) =>
    operation "S-LIBRARY-042" name <| withField
      (proved (theorems.map (ns ++ ·)) (claims ++ common) assumptions) "referenceInstructionBound" (encode cost)
  if (Bytes.Fill.certify? proc).isSome then
    return claim "fill" "4*n + 8" ["Fill.Certificate.fills","Fill.Certificate.rejects"]
      ["Every selected byte takes the given value in 0..255. A larger input word refuses before reading or changing any byte"]
  if (Bytes.Reverse.certify? proc).isSome then
    return claim "reverse" "13*ceil(n/2) + 6" ["Reverse.Certificate.reverses","Reverse.involution","Edited.unchanged"]
      ["The byte at each index i comes from index n−1−i. A second reversal restores the entire original memory"]
  none

private def byteRead (p : Checked) (proc : CheckedProc) : Option Value := do
  let ns := "Vive.Core.Reference.Library.Bytes.Order."
  let common := ["Both view descriptors and the entire memory are preserved"]
  let assumptions := ["Two backed byte views with lengths < 2^64 and a vacant result slot",
    "The instruction bound uses n, the shorter length"]
  let claim := fun (name cost : String) (theorems claims : List String) =>
    operation "S-LIBRARY-042" name <| withField
      (proved (theorems.map (ns ++ ·)) (claims ++ common) assumptions) "referenceInstructionBound" (encode cost)
  if (Bytes.Order.PrefixWorker.certify? proc).isSome then
    return claim "compare_prefix" "6*n + 8" ["PrefixWorker.Certificate.compares"]
      ["For equal-length inputs, returns 0, 1 or 2 according to the first differing byte"]
  if let some d := Bytes.Order.Read.certify? p proc .compare then
    return claim "compare" s!"{d.cost.rate}*n + {d.cost.fixed}"
      ["Read.runs","Pair.less_iff","Pair.equal_iff","Pair.greater_iff"]
      ["Unsigned lexicographic order: 0 for less, 1 for equal, 2 for greater. Shorter equal prefixes come first"]
  if let some d := Bytes.Order.Read.certify? p proc .equal then
    return claim "equal" s!"{d.cost.rate}*n + {d.cost.fixed}" ["Read.runs","Pair.equal_iff"]
      ["The Boolean result is true exactly when the lengths and all corresponding bytes match"]
  none

/-- Functional specifications are identified by their checked effect
    on the public parameters, independent of the worker's spelling. -/
def librarySemantics (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.span => search p proc
  | some Ty.mutbytes => byteEdit proc
  | some Ty.bytes => byteRead p proc
  | _ => none
end Vive.Compiler.Coverage
