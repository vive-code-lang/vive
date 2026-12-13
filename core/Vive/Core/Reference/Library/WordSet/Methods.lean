-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.WordSet.Read.Provider
import Vive.Core.Reference.Library.WordSet.Init.Provider
import Vive.Core.Reference.Library.WordSet.Clear.Provider
import Vive.Core.Reference.Library.WordSet.Write.Replace

/-! Core word-set operations on their raw slot frames. -/
namespace Vive.Core.Reference.Library.WordSet.Methods
open Adapter Adapter.Raw
variable [DecidableEq Instr]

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
private def write (insert : Bool) (layout : Adapter.Layout) (success refusal frame : String) :=
  project ⟨raw++"Write.spec",setModel,success,refusal,frame,"slots below high water mark"⟩
    layout (WordSet.Write.spec insert) (fun p => WordSet.Write.paths p insert)

private def noSpace := "Refuses unrepresentable growth or denied allocation, retaining the set and scalar"
private def offered := "Consumes the word on success. Reuses the first hole before growing. Records exact allocation effects"

def reserve := write false (scalar 2)
  "Reserves capacity for the live count plus the increment, retaining all residents in order"
  noSpace "Retains the additional count and records exact allocation effects"
def insert := write true (scalar 2 true [1])
  "Returns 1 on insertion and 0 on a duplicate" noSpace offered
def tryInsert := write true {scalar 2 false [1] with status := .tag (.output 3) 1}
  "Stores a fresh key" "Refuses duplicate keys or failed growth, retaining the set and key" offered

def replace := rule (raw++"Write.Replace.spec") setModel
  "Returns Some of the displaced resident on a hit, or None when inserting a fresh key"
  noSpace "Consumes the offer on success. A hit preserves the directory, row, capacity and memory"
  "slots below high water mark" WordSet.Write.Replace.spec WordSet.Write.Replace.certify?

def setRead (q : WordSet.Read.Provider.Op) (success : String) :=
  let refusal := match q with
    | .erase | .take | .get => "An absent key refuses with the set and query retained"
    | _ => "Always succeeds"
  let frame := match q with
    | .erase | .take => "Retains the query, other residents, capacity and memory. The hole becomes reusable"
    | .drop => "Consumes the set, releases its directory identity, and relinquishes four words of capacity per slot"
    | _ => "Retains all inputs and memory"
  rule (raw++"Read.Provider.spec") setModel success refusal frame "slots below high water mark"
    (WordSet.Read.Provider.spec q) (WordSet.Read.Provider.certify? q)
def get : Registry
  | "set_init",[.word] => some setInit
  | "set_clear",[.word] => some setClear
  | "set_try_insert",[.word] => some tryInsert
  | "set_insert_if_absent",[.word] => some insert
  | "set_replace",[.word] => some replace
  | "set_reserve",[.word] => some reserve
  | "set_len",[.word] => some (setRead .len "Returns the number of resident keys")
  | "set_capacity",[.word] => some (setRead .cap "Returns the sparse capacity")
  | "set_drop",[.word] => some (setRead .drop "Releases the set")
  | "set_contains",[.word] => some (setRead .contains "Returns 1 iff the key is present")
  | "set_get",[.word] => some (setRead .get "Borrows the resident matching the query")
  | "set_take",[.word] => some (setRead .take "Removes and returns the exact resident")
  | "set_erase",[.word] => some (setRead .erase "Removes the resident matching the borrowed key")
  | _,_ => none

end Vive.Core.Reference.Library.WordSet.Methods
