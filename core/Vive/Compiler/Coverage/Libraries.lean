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
import Vive.Core.Reference.Library.Bytes.Fill.Reader
import Vive.Core.Reference.Library.Bytes.Order.Read

namespace Vive.Compiler.Coverage
open Core Reference.Library ProofReport Libraries
open JsonOutput (Value encode)

private def searchClaim : Search.Query → String
  | .bound .lower => "First index whose value is at least the key, or the length"
  | .bound .upper => "First index whose value exceeds the key, or the length"
  | .binary => "Success at the first match, or ordinary refusal carrying the insertion index"
  | .find | .position => "Tag 0 at the first match, or tag 1 with the insertion index"
  | .bounds | .interval => "Tag 1 with the half-open range of all matches, or tag 0 with two equal insertion indexes"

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
  if let some impl := Bytes.Fill.read? p proc then
    let evidence := ["Vive.Core.Reference.Library.Adapter.Implementation.executes",ns ++ "Fill.Request.edited",ns ++ "Edited.unique"]
    let claims := [
      "Fills exactly n bytes from the requested first index, preserving the parent descriptor, all bytes outside the window and all other memory state",
      "Refuses with memory unchanged if the value exceeds 255 or the complete range falls outside the view. These conditions also apply when n is zero"]
    let inputs := ["A mutable stored view, backed if nonempty. The three unsigned words give the first index, the count n and the fill value"]
    return operation "S-LIBRARY-042" "fill" <| withField (proved evidence claims inputs)
      "referenceInstructionBound" (encode s!"{impl.cost.rate}*n + {impl.cost.fixed}")
  let common := ["Returns the length of the selected view, preserving every byte outside it and all other memory state"]
  let assumptions := ["Mutable stored byte view with length n < 2^64, backed if nonempty, and a vacant result slot"]
  let claim := fun (name cost : String) (theorems claims : List String) =>
    operation "S-LIBRARY-042" name <| withField
      (proved (theorems.map (ns ++ ·)) (claims ++ common) assumptions) "referenceInstructionBound" (encode cost)
  let ⟨form,c⟩ ← Bytes.Edit.certify? p proc
  let cost := c.worker.cost
  match form with
  | .wide =>
    return claim "fill" s!"{cost.rate}*n + {cost.fixed}" ["Edit.edited","Edit.Certificate.rejects","Edited.unique"]
      ["The caller fills every selected byte with its argument. Values above 255 refuse during preflight"]
  | .byte =>
    return claim "fill" s!"{cost.rate}*n + {cost.fixed}" ["Edit.edited","Edited.unique"]
      ["For an input in 0..255, every selected byte takes that value"]
  | .reverse =>
    return claim "reverse" s!"{cost.rate}*ceil(n/2) + {cost.fixed}" ["Edit.edited","Reverse.involution","Edited.unique"]
      ["The caller reverses the selected byte sequence. Repeating the call restores the original memory"]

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

private def collectionValue? (p : Checked) (proc : CheckedProc) : Option Value := do
  let ty := (← proc.decl.args.head?).ty
  let Ty.named name _ := (match ty with | .ref t => t | _ => ty) | none
  let [backing] := (← p.findRecord? name).fields | none
  match backing.ty with
  | .buf elem => Libraries.vectorValue? p proc elem
  | .named _ [.word,.word] => Libraries.mapValue? p proc
  | _ => none

private def byInput (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.span => search p proc <|> Libraries.words? p proc
  | some Ty.mutbytes => byteEdit p proc <|> Libraries.endian? p proc
  | some Ty.bytes => byteRead p proc <|> Libraries.endian? p proc <|> Libraries.utf8? p proc
  | _ => none

/-- A member name, call instance or reply shape suggests an operation.
    The reader must prove it for the entire selected procedure. -/
def librarySemantics (p : Checked) (proc : CheckedProc) (named : InstanceNames.Rows) : Option Value :=
  let method worker name types :=
    Libraries.wordHash? p proc worker name types <|>
    Libraries.dequeCaller? p proc name types <|> Libraries.collectionCaller? p proc name types
  byInput p proc <|> method proc (Identifier.short proc.decl.sourceName) (proc.decl.params.map Ty.var) <|>
  Libraries.firstCall? p proc named method <|>
  Libraries.indexedRead? p proc <|> Libraries.vector? p proc <|> Libraries.deque? p proc <|> Libraries.order? p proc <|> collectionValue? p proc

end Vive.Compiler.Coverage
