-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Search.Window.Adapter
import Vive.Core.Reference.Library.Bytes.Fill
import Vive.Core.Reference.Library.Bytes.Reverse
import Vive.Core.Reference.Library.Bytes.Order.Read
import Vive.Core.Reference.Library.WordMap.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Clear.Read
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read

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


private def makeMap (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordMap.Init.certify? p proc
  let ns := "Vive.Core.Reference.Library.WordMap.Init."
  return report "S-LIBRARY-032" "hashmap.init" d.steps
    [ns ++ "Certificate.constructs",ns ++ "Request.success",ns ++ "Request.refusal",ns ++ "Request.zero"]
    ["Returns Ok with a valid empty map of the smallest legal width offering the requested usable capacity",
     "Returns Err(0) exactly when all legal layouts are too small or the modeled allocator denies the request",
     "The reservation is retained on both exits. A zero reservation succeeds without allocation"]
    ["Unsigned word reservation and vacant tagged output"]

private def mapClaim : WordMap.Query → String
  | .len => "Returns Ok with the exact number of occupied buckets"
  | .capacity => "Returns Ok with the usable capacity, the bucket count minus its integer quarter"
  | .isEmpty => "Returns Ok(true) exactly when the map contains zero entries"
  | .get => "Returns Ok with the stored value, including zero, or Err(0) on a miss"
  | .contains => "Returns Ok(true) exactly when the requested key is stored"
  | .release => "Returns Ok(0), consumes the owner and subtracts its backing size from held memory"

private def mapAssumptions :=
  ["Word map in the representation of Table.owner with Table.Valid, and vacant output slots",
   "Bucket count zero or power of two from 8 to 2^63, load at most three quarters, unique keys and no holes before a resident on its probe path"]

private def mapSize (q : WordMap.Size.Operation) := match q with
  | .reserve => "Ensures enough usable capacity for the live count plus the additional amount. Overflow refuses with original memory"
  | .shrink => "Chooses the smallest legal backing for the live count and minimum, keeping the current backing if the minimum is at or above capacity"
  | .fit => "Chooses the smallest legal backing for all live entries. An empty map releases its backing"

private def wordMap (p : Checked) (proc : CheckedProc) : Option Value := do
  if let some d := WordMap.Clear.certify? p proc then
    let spec := proved ["Vive.Core.Reference.Library.WordMap.Clear.Certificate.clears"]
      ["Returns Ok(0) and the same size backing with every slot vacant, preserving usable capacity and memory"]
      ["Word map in the representation of Table.owner, backing width < 2^64 and vacant outputs"]
    let cost := s!"{d.cost.fixed} + {d.cost.rate} per resident"
    return operation "S-LIBRARY-037" "hashmap.clear" (withField spec "referenceInstructionBound" (encode cost))
  for q in WordMap.Remove.Operation.all do
    if let some d := WordMap.Remove.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordMap.Remove."
      let claim := match q with
        | .remove => "Returns Ok with the stored value, including zero"
        | .removeEntry => "Passes a reference to a separate key snapshot. Both the loan and its snapshot are dropped on either return. A hit publishes the key followed by its value"
        | .takeEntry => "Passes the query as a word. A hit publishes the key followed by its value"
      let route := match q with
        | .remove => []
        | .removeEntry => ["Binding.Certificate.passes","Binding.releaseTemps","Binding.snapshots"]
        | .takeEntry => ["Binding.Certificate.passes","Binding.invocation"]
      let spec := proved ((["Certificate.removes","guarantee","Close.Certificate.repairs"] ++ route).map (ns ++ ·))
        [claim,"Removes exactly the queried key on a hit, keeping every other resident reachable under cyclic probing",
         "A miss returns Err(0) with the original map. Both outcomes preserve usable capacity, key snapshot and all memory"]
        mapAssumptions
      let cost := s!"{d.public_.cost.fixed} + {d.public_.cost.rate} per bucket"
      let rule := if q.pair then "S-LIBRARY-043" else "S-LIBRARY-033"
      return operation rule ("hashmap." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  for q in WordMap.Write.Operation.all do
    if let some d := WordMap.Write.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordMap.Write."
      let (rule,claim) := match q with
        | .insert => ("S-LIBRARY-032","Inserts a fresh key with Ok(1), or keeps the original pair with Ok(0) for a duplicate")
        | .upsert => ("S-LIBRARY-034","Inserts a fresh pair or replaces the value of a resident in place, returning Ok(0)")
      let spec := proved [ns ++ "Certificate.writes",ns ++ "Request.guarantee",ns ++ "Request.before"]
        [claim,"Preserves every other pair and both scalar snapshots. Duplicate keys and writes with spare capacity require no allocation",
         "Growth obeys the exact allocation policy. Refusal returns Err(0) with the identical original map"]
        mapAssumptions
      let cost := s!"{d.cost.fixed} + {d.cost.rate} * Write.Request.units"
      return operation rule ("hashmap." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  for q in WordMap.Size.Operation.all do
    if let some d := WordMap.Size.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordMap."
      let spec := proved [ns ++ "Size.Certificate.manages",ns ++ "Size.Request.guarantee",ns ++ "Rehash.Certificate.rehashes"]
        [mapSize q,"Preserves all stored pairs, map validity, and the argument snapshot on both outcomes",
         "Returns Ok(0) on success, Err(0) with the original table on refusal, and the exact allocation effects"]
        mapAssumptions
      let cost := s!"{d.cost.fixed} + {d.cost.rate} * Size.Request.units"
      return operation "S-LIBRARY-036" ("hashmap." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  for q in WordMap.Query.all do
    if let some d := WordMap.Inspect.certify? p proc q then
      let rule := if q == .contains || q == .isEmpty then "S-LIBRARY-035" else "S-LIBRARY-032"
      let ns := "Vive.Core.Reference.Library.WordMap."
      let extra := if q == .release then ["Preserves all other memory fields"]
        else ["Preserves the map, any query key, and all memory including allocation counters"]
      let spec := proved [ns ++ "Read.executes",ns ++ "Table.Unique.lookup",ns ++ "Table.Valid.terminal"]
        (mapClaim q :: extra)
        mapAssumptions
      let cost := s!"{d.cost.fixed} + {d.cost.rate} per skipped bucket"
      return operation rule ("hashmap." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

/-- Functional specifications are identified by their checked effect
    on the public parameters, independent of the worker's spelling. -/
def librarySemantics (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.word => makeMap p proc
  | some Ty.span => search p proc
  | some Ty.mutbytes => byteEdit proc
  | some Ty.bytes => byteRead p proc
  | some (.named "HashMap" _) | some (.ref (.named "HashMap" _)) => wordMap p proc
  | _ => none
end Vive.Compiler.Coverage
