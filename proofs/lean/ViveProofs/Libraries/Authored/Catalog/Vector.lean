-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Projection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.WordVector.Edit.Reader
import Vive.Core.Reference.Library.WordVector.Insert.Reader
import Vive.Core.Reference.Library.WordVector.Erase.Reader
import Vive.Core.Reference.Library.WordVector.Transfer.Reader
import Vive.Core.Reference.Library.WordVector.Resize.Reader
import Vive.Core.Reference.Library.WordVector.Dedup.Reader
import Vive.Core.Reference.Library.WordVector.Capacity.Reader

/-! Raw vector operations projected from their sequence
    models, with exact preflight and storage outcomes. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
namespace Vector
private def model (spec success refusal frame unit : String) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordVector."++spec,"A word buffer with length ≤ capacity < 2^64",
    success,refusal,frame,unit⟩
def init :=
  project ⟨"Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.spec",
    "Any requested capacity","Creates an empty vector with the requested capacity",
    "Refuses denied allocation, with no owner published","Preserves the capacity argument and tracks the allocation request","constant"⟩
    (packed [none,some 0] 1) WordVector.Capacity.Init.Request.spec WordVector.Capacity.Init.cases_
def read (q : WordVector.Read.Query) (result : String) (loan := false) :=
  project (model "Read.Query.call" result (if q=.get then "Refuses an out-of-range index" else "Always succeeds")
    "Preserves all inputs and memory" "first-match position") (if loan then borrow 2 else scalar (if q.keyed then 2 else 1) true)
    q.call (fun p => WordVector.Read.cases_ p q)
def capacity (q : WordVector.Capacity.Operation) (result : String) :=
  rule "Vive.Core.Reference.Library.WordVector.Capacity.Operation.spec" "A word buffer with length ≤ capacity < 2^64"
    result "Refuses unrepresentable size or denied growth, retaining the original vector"
    "Retains all items in order and the scalar arguments; tracks the exact held count and request history"
    "constant" (q.spec true) (fun p proc => WordVector.Capacity.worker? p proc q)
def insert (q : WordVector.Insert.Operation) (n : Nat) (result : String) :=
  project (model "Insert.Operation.spec" result "Refuses an invalid index, unrepresentable growth or denied allocation"
    "Consumes the item on success. Retains all arguments on refusal, with the exact allocation history"
    "suffix length") (scalar n false [n-1]) q.spec (fun p => WordVector.Insert.cases_ p q)
def edit (q : WordVector.Edit.Operation) (layout : Layout) (result refusal : String) :=
  project (model "Edit.Operation.spec" result refusal (if q=.release then "Consumes the vector and releases its capacity"
    else "Retains capacity and memory, preserving the owner on refusal") "input length")
    layout q.spec (fun p => WordVector.Edit.cases_ p q)
def exchange : Layout := {scalar 3 with success:=[.output 0,.output 1,.output 4]}
def erase (q : WordVector.Erase.Operation) (n) (result : String) :=
  project (model "Erase.Operation.spec" result (if q=.remove then "Refuses an out-of-range index" else "Always succeeds")
    "Retains capacity and memory" "suffix length") (scalar n (q==.remove)) q.spec (fun p => WordVector.Erase.cases_ p q)
def append :=
  project (model "Transfer.Request.spec" "Appends the donor's items in order, leaving the donor empty"
    "Refuses size overflow or denied growth, retaining both owners"
    "Retains both backing owners and tracks the capacity change" "donor length")
    (scalar 2) (WordVector.Transfer.Request.spec (q:=.append)) (fun p => WordVector.Transfer.cases_ p .append)
def splitOff :=
  project (model "Transfer.Request.spec" "Keeps the prefix and returns the suffix in a fresh vector"
    "Refuses an invalid cut or denied allocation before changing the source"
    "Retains the source capacity and cut, accounting for any new allocation" "suffix length")
    (packed [some 0,some 1,none] 2) (WordVector.Transfer.Request.spec (q:=.splitOff)) (fun p => WordVector.Transfer.cases_ p .splitOff)
def extendTo (wordCopy : Bool) :=
  rule "Vive.Core.Reference.Library.BufferRepeat.Fill.Request.spec" "A vector with length ≤ capacity < 2^64, a target length and a copyable seed"
    "Appends copies up to the target, retaining a longer prefix unchanged"
    "Refuses a target above capacity without changing the vector"
    "Preserves the original residents, capacity, seed and memory" "number of appended residents"
    (BufferRepeat.Fill.Request.spec (wordCopy:=wordCopy)) (BufferRepeat.Fill.read? wordCopy)
def resize :=
  project (model "Resize.spec" "Truncates to the requested length or extends with the seed word"
    "Refuses denied growth with the vector retained" "Retains the scalar inputs and tracks allocation state" "absolute change in length")
    (scalar 3) WordVector.Resize.spec WordVector.Resize.cases_
def dedup :=
  project (model "Dedup.spec" "Removes consecutive duplicates (List.eraseReps)" "Always succeeds"
    "Retains the vector capacity and memory" "input length") (scalar 1) WordVector.Dedup.spec WordVector.Dedup.cases_
private def bad := "Refuses an out-of-range index"
def get : Registry
  | "vector_init",[.word] => some init
  | "vector_get",[.word] => some (read .get "Returns a shared reference to the indexed item" true)
  | "vector_split_off",[.word] => some splitOff
  | "vector_len",[.word] => some (read .len "Returns the live item count")
  | "vector_capacity",[.word] => some (read .capacity "Returns the allocation capacity")
  | "vector_is_empty",[.word] => some (read .isEmpty "Returns 1 iff length is zero")
  | "vector_read_word",[] => some (read .get "Returns the word at the given index")
  | "vector_reserve",[.word] => some (capacity .reserve "Ensures room for the live items plus an additional count using geometric growth")
  | "vector_reserve_exact",[.word] => some (capacity .reserveExact "Ensures room for the live items plus an additional count using exact growth")
  | "vector_shrink_to",[.word] => some (capacity .shrinkTo "Shrinks the allocation without going below the length or the minimum")
  | "vector_shrink_to_fit",[.word] => some (capacity .shrinkToFit "Trims the allocation to the live length")
  | "vector_push",[.word] => some (insert .push 2 "Appends the word at the end")
  | "vector_insert",[.word] => some (insert .insert 3 "Inserts the word at the selected position, shifting the suffix right")
  | "vector_remove",[.word] => some (erase .remove 2 "Returns and removes the selected word, shifting the suffix left")
  | "vector_truncate",[.word] => some (erase .truncate 2 "Retains at most the requested prefix")
  | "vector_clear",[.word] => some (erase .clear 1 "Removes all live items")
  | "vector_pop",[.word] => some (edit .pop (scalar 1 true) "Returns and removes the last item" "Refuses an empty vector")
  | "vector_swap_remove",[.word] => some (edit .swapRemove (scalar 2 true) "Replaces the removed word with the last item" bad)
  | "vector_swap",[.word] => some (edit .swap (scalar 3) "Swaps the two selected words" bad)
  | "vector_replace_word",[] => some (edit .replace (scalar 3 true) "Replaces a word and returns the displaced item" bad)
  | "vector_exchange",[.word] => some (edit .replace exchange "Exchanges the selected item with the caller’s item" bad)
  | "vector_drop",[.word] => some (edit .release (scalar 1) "Disposes the vector" "Always succeeds")
  | "vector_append",[.word] => some append
  | "vector_extend_to",[t] => some (extendTo (t == .word))
  | "vector_resize_words",[] => some resize
  | "vector_dedup",[.word] => some dedup
  | _,_ => none
end Vector
end Catalog

end ViveProofs.Libraries.Authored
