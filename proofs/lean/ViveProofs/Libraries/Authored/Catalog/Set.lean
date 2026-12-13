-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.WordSet.Read.Provider
import Vive.Core.Reference.Library.WordSet.Init.Provider
import Vive.Core.Reference.Library.WordSet.Clear.Provider
import Vive.Core.Reference.Library.WordSet.Write.Provider

/-! Core word-set operations on their raw slot frames. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
def setModel := "A consistent word set with distinct residents, valid bucket and free-list links, and 3×capacity<2^64"
private def raw := "Vive.Core.Reference.Library.WordSet."
def setInit := rule (raw++"Init.Provider.spec") "A word reserve"
  "Returns an empty set at the least legal width covering the request"
  "Refuses an oversize or denied request. Any partially acquired sparse backing is released"
  "Retains the reserve word. Records both requests when needed and the acquired owner identity"
  "constant" WordSet.Init.Provider.spec WordSet.Init.Provider.certify?
def setClear := rule (raw++"Clear.Provider.spec") setModel "Removes all residents and resets the high water mark"
  "Always succeeds" "Preserves capacity, both allocations and memory" "slot capacity"
  WordSet.Clear.Provider.spec WordSet.Clear.Provider.certify?
def setWrite (insert : Bool) := rule (raw++"Write.Provider.spec") setModel
  (if insert then "Inserts the word and returns 1 for a new key, 0 for a duplicate"
   else "Reserves capacity for the live count plus the increment, retaining all residents in order")
  "Refuses unrepresentable growth or denied allocation, returning the original set and scalar"
  (if insert then "Consumes the incoming word on success. Reuses the first hole before growing. Tracks exact allocation outcomes"
   else "Retains the additional count and tracks exact allocation outcomes")
  "slots below high water mark" (WordSet.Write.Provider.spec insert) (WordSet.Write.Provider.certify? insert)

def setRead (q : WordSet.Read.Provider.Op) (success : String) :=
  let refusal := match q with
    | .erase _ | .take _ | .get => "An absent key refuses with the set and query retained"
    | _ => "Always succeeds"
  let frame := match q with
    | .erase _ | .take _ => "Retains the query, other residents, capacity and memory. The hole becomes reusable"
    | .drop => "Consumes the set, releases its directory identity, and relinquishes four words of capacity per slot"
    | _ => "Retains all inputs and memory"
  rule (raw++"Read.Provider.spec") setModel success refusal frame "slots below high water mark"
    (WordSet.Read.Provider.spec q) (WordSet.Read.Provider.certify? q)
def set : Registry
  | "set_init",[.word] => some setInit
  | "set_clear",[.word] => some setClear
  | "set_insert_if_absent",[.word] => some (setWrite true)
  | "set_reserve",[.word] => some (setWrite false)
  | "set_len",[.word] => some (setRead .len "Returns the number of resident keys")
  | "set_capacity",[.word] => some (setRead .cap "Returns the sparse capacity")
  | "set_drop",[.word] => some (setRead .drop "Releases the set")
  | "set_contains",[.word] => some (setRead .contains "Returns 1 iff the key is present")
  | "set_get",[.word] => some (setRead .get "Borrows the resident matching the query")
  | "set_take",[.word] => some (setRead (.take false) "Removes and returns the exact resident")
  | "set_take_ref",[.word] => some (setRead (.take true) "Removes and returns the word equal to the borrowed key")
  | "set_erase",[.word] => some (setRead (.erase false) "Removes exactly the resident")
  | "set_erase_ref",[.word] => some (setRead (.erase true) "Removes exactly the resident matching the borrowed key")
  | _,_ => none
end Catalog

end ViveProofs.Libraries.Authored
