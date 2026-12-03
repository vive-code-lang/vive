-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordSet.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def reportSet (name meaning : String) (cost : Adapter.Cost) (more : List String := []) (unit := "slot below the high water mark") :=
  let result := proved ("Vive.Core.Reference.Library.Adapter.Implementation.executes" :: more.map ("Vive.Core.Reference.Library.WordSet." ++ ·))
    [meaning]
    ["Each incoming set has distinct keys and a valid directory. Every index below the high water mark belongs to one bucket chain or the free list",
     "The high water mark is at most the sparse capacity and the directory occupies three words per slot, fitting in a word",
     "Arbitrary allocation policy and memory, with vacant result slots"]
  operation "VC-007" ("hashset." ++ name) (withField result "referenceInstructionBound"
    (encode s!"{cost.fixed} + {cost.rate} per {unit}"))

def set? (p : Checked) (proc : CheckedProc) : Option Value := do
  if let some c := WordSet.Write.certify? p proc true then
    return reportSet "insert" "Returns Inserted(0) for a duplicate and Inserted(1) for a new resident. Reuses vacant slots before growing. Denied growth preserves the set and the caller’s key"
      c.worker.cost ["Write.inserted","Write.available","Write.duplicate","Write.unchanged","Write.consistent"]
  if let some c := WordSet.Write.certify? p proc false then
    return reportSet "reserve" "Reserves space for the live key count plus the supplied amount. Both rehash paths preserve physical resident order. Size overflow and allocation refusal preserve the set"
      c.worker.cost ["Write.reserves","Write.spare","Write.noSpace","Write.unchanged","Rehash.held"]
  if let some c := WordSet.Clear.certify? p proc then
    return reportSet "clear" "Removes every key, retaining both allocations and their full capacity. The empty owner has a valid directory and no free-list entries"
      c.worker.cost ["Clear.valid","Clear.Heads.Certificate.resets"] "slot of capacity"
  if let some c := WordSet.Init.certify? p proc then
    return reportSet "init" "Produces an empty set at the least legal capacity (zero or powers of two 4..2^62). Oversize requests refuse before allocation. Denied requests release any partial storage"
      c.worker.cost ["Init.Request.enough","Init.Request.held","Init.Request.large"]
  for q in WordSet.Read.Query.all do
    if let some c := WordSet.Read.certify? p proc q then
      let meaning := match q with
        | .len => "Returns the number of resident words"
        | .capacity => "Returns the capacity of the sparse slot backing"
        | .release => "Consumes the owner, releases its directory and returns four words of capacity per slot"
        | .contains => "Returns 1 exactly when the query is a resident word, preserving the owner"
        | .remove => "Unlinks the resident on a hit or returns Refused(0) on a miss. Capacity is retained"
        | .take => "Removes and returns the exact resident on a hit or returns Refused(0) on a miss"
      let claims := if q.erases then ["erased","erased_members"] else if q = .contains then ["member"] else []
      return reportSet q.name meaning c.worker.cost claims
  none

end Vive.Compiler.Coverage.Libraries
