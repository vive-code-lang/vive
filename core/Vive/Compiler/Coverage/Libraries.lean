-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Order
import Vive.Compiler.Coverage.Libraries.WordHash
import Vive.Compiler.Coverage.Libraries.DequeCaller
import Vive.Compiler.Coverage.Libraries.SequenceCaller
import Vive.Compiler.Coverage.Libraries.UTF8
import Vive.Compiler.Coverage.Libraries.Endian
import Vive.Compiler.Coverage.Libraries.WordSpan
import Vive.Core.Reference.Library.Search.Window.Adapter
import Vive.Core.Reference.Library.Bytes.Edit.Reader
import Vive.Core.Reference.Library.Bytes.Order.Read

namespace Vive.Compiler.Coverage
open Core Reference.Library ProofReport Libraries
open JsonOutput (Value encode)

private def searchClaim : Search.Query → String
  | .bound .lower => "First index whose value is at least the key, or the length"
  | .bound .upper => "First index whose value exceeds the key, or the length"
  | .binary => "Success at the first match, or ordinary refusal carrying the insertion index"
  | .find => "Tag 0 at the first match, or tag 1 with the insertion index"
  | .bounds => "Tag 1 with the half-open range of all matches, or tag 0 with two equal insertion indexes"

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

private def byteEdit (p : Checked) (proc : CheckedProc) : Option Value := do
  let ns := "Vive.Core.Reference.Library.Bytes."
  let common := ["Returns the length of the selected view, preserving every byte outside it and all other memory state"]
  let assumptions := ["Mutable byte view with length n < 2^64, backed if nonempty, and a vacant result slot"]
  let claim := fun (name cost : String) (theorems claims : List String) =>
    operation "S-LIBRARY-042" name <| withField
      (proved (theorems.map (ns ++ ·)) (claims ++ common) assumptions) "referenceInstructionBound" (encode cost)
  if (Bytes.Fill.certify? proc).isSome then
    return claim "fill" "4*n + 8" ["Fill.Certificate.forView","Fill.Certificate.rejects"]
      ["Every selected byte takes the given value in 0..255. A larger input word refuses before reading or changing any byte"]
  if (Bytes.Reverse.certify? proc).isSome then
    return claim "reverse" "13*ceil(n/2) + 6" ["Reverse.Certificate.forView","Reverse.involution","Edited.unchanged"]
      ["The byte at each index i comes from index n−1−i. A second reversal restores the entire original memory"]
  if let some c := Bytes.Edit.certify? p proc .fill then
    return claim "fill" s!"{c.worker.cost.rate}*n + {c.worker.cost.fixed}" ["Edit.edited","Edit.Certificate.rejects","Edited.unique"]
      ["The caller fills every selected byte with its argument. Values above 255 refuse during preflight"]
  if let some c := Bytes.Edit.certify? p proc .reverse then
    return claim "reverse" s!"{c.worker.cost.rate}*ceil(n/2) + {c.worker.cost.fixed}" ["Edit.edited","Reverse.involution","Edited.unique"]
      ["The caller reverses the selected byte sequence. Repeating the call restores the original memory"]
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


private def byInput (p : Checked) (proc : CheckedProc) (named : InstanceNames.Rows) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.span => search p proc <|> Libraries.words? p proc
  | some Ty.mutbytes => byteEdit p proc <|> Libraries.endian? p proc
  | some Ty.bytes => byteRead p proc <|> Libraries.endian? p proc <|> Libraries.utf8? p proc <|>
    Libraries.firstCall? p proc named (Libraries.wordHash? p proc)
  | _ =>
    let sequence name types :=
      Libraries.dequeCaller? p proc name types <|> Libraries.sequenceCaller? p proc name types
    Libraries.firstCall? p proc named (fun worker name types =>
      Libraries.wordHash? p proc worker name types <|> sequence name types) <|>
    sequence (Identifier.short proc.decl.sourceName) (proc.decl.params.map Ty.var) <|>
    Libraries.indexedRead? p proc <|>
    Libraries.vector? p proc <|> Libraries.deque? p proc <|> Libraries.order? p proc

/-- Each reader checks the selected graph against a functional specification. -/
def librarySemantics (p : Checked) (proc : CheckedProc) (named : InstanceNames.Rows) : Option Value :=
  byInput p proc named <|> Libraries.wordHash? p proc proc (Identifier.short proc.decl.sourceName) []

end Vive.Compiler.Coverage
