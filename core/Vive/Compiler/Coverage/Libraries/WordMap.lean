-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordMap.Read
import Vive.Core.Reference.Library.WordMap.Init.Read
import Vive.Core.Reference.Library.WordMap.Clear.Read
import Vive.Core.Reference.Library.WordMap.Size.Read
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read
import Vive.Core.Reference.Library.WordMap.Iteration.Read

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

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

private def lifecycle : WordMap.Iteration.Operation → String
  | .enter _ => "Transfers the complete map backing to the new cursor at position zero, without allocation"
  | .count _ => "Returns Ok with the exact remaining count and preserves the entire cursor and memory"
  | .recover => "Returns the valid reusable map for an empty drain, or the original drain on refusal. Both outcomes preserve capacity and memory"
  | .release _ => "Consumes every remaining pair and releases the entire backing. Returns Ok(0)"

private def iteration (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordMap.Iteration.Operation.all do
    if let some d := WordMap.Iteration.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordMap.Iteration."
      let spec := proved [ns ++ "Certificate.call",ns ++ "Cursor.Ready.recover",ns ++ "Discard.Certificate.disposes"]
        [lifecycle q, "The selected consuming iterator yields the first remaining stored pair on each internal advance"]
        ["Legal backing width, cursor in bounds, vacant prefix before the cursor and fresh result slots"]
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} * Iteration.Operation.units"
      let named := withField spec "operation" (encode ("hashmap." ++ q.name))
      let section_ := withField named "section" (encode "Owning word-map resource operations")
      return withField section_ "referenceInstructionBound" (encode cost)
  none

def map? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some Ty.word => makeMap p proc
  | some (.named "HashMap" _) | some (.ref (.named "HashMap" _)) => wordMap p proc <|> iteration p proc
  | some (.named "HashMapIntoIter" _) | some (.named "HashMapDrain" _) | some (.ref (.named "HashMapDrain" _)) =>
      iteration p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
