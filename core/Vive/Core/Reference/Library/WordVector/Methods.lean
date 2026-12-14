-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.Collection.Dense.Edit.Remove
import Vive.Core.Reference.Library.Collection.Dense.Edit.Endpoints
import Vive.Core.Reference.Library.WordVector.Transfer.Reader
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reader
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Reader
import Vive.Core.Reference.Library.VectorConstruction
import Vive.Core.Reference.Library.Compaction.Clear
import Vive.Core.Reference.Library.Collection.Dense.Insert.Indexed
import Vive.Core.Reference.Library.Collection.Dense.Batch.Extend
import Vive.Core.Reference.Library.Collection.Dense.Batch.Rows
import Vive.Core.Reference.Library.Collection.Dense.Batch.Assign
import Vive.Core.Reference.Library.Collection.Dense.Batch.Write
import Vive.Core.Reference.Library.WordVector.Dedup.Reader
import Vive.Core.Reference.Library.VectorDedup.Owners.Reader
import Vive.Core.Reference.Library.VectorPop
import Vive.Core.Reference.Library.WordVector.Capacity.Reader

/-! Raw vector operations projected from their sequence
    models, with exact preflight and storage outcomes. -/
namespace Vive.Core.Reference.Library.WordVector.Methods
open Adapter Adapter.Raw

variable [DecidableEq Instr]

private def model (spec success refusal frame unit : String) : Meaning :=
  ⟨"Vive.Core.Reference.Library.WordVector."++spec,"A word buffer with length ≤ capacity < 2^64",
    success,refusal,frame,unit⟩
def initAt (capacityFirst : Bool) : Raw.Contract :=
  project ⟨"Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.spec",
    "Any requested capacity","Creates an empty vector with the requested capacity",
    "Refuses denied allocation, with no owner published","Preserves the capacity argument and tracks the allocation request","constant"⟩
    (packed (if capacityFirst then [some 0,none] else [none,some 0]) 1)
    WordVector.Capacity.Init.Request.spec WordVector.Capacity.Init.cases_
def read (q : WordVector.Read.Query) (result : String) :=
  project (model "Read.Query.call" result "Always succeeds" "Preserves all inputs and memory" "constant") (scalar 1 true)
    q.call (fun p => WordVector.Read.cases_ p q)
def capacity (q : WordVector.Capacity.Operation) (result : String) :=
  rule "Vive.Core.Reference.Library.WordVector.Capacity.Operation.spec" "A word buffer with length ≤ capacity < 2^64"
    result "Refuses unrepresentable size or denied growth, retaining the original vector"
    "Retains all items in order and the scalar arguments; tracks the exact held count and request history"
    "constant" (q.spec true) (fun p proc => WordVector.Capacity.worker? p proc q)
private def dense := "arbitrary vector residents with length ≤ capacity < 2^64"
private def held := "retains the capacity, indices and memory"
def pop := rule "Collection.Dense.Edit.Request.pop" dense
  "transfers the last resident and retains the earlier ones"
  "an empty vector leaves the result vacant" held "constant"
  Collection.Dense.Edit.Request.pop Collection.Dense.Edit.pop?
def swap := rule "Collection.Dense.Edit.Request.swap" dense
  "exchanges the indexed residents, including a swap with itself"
  "an index outside the live sequence leaves every resident in place" held "constant"
  Collection.Dense.Edit.Request.swap Collection.Dense.Edit.swap?
omit [DecidableEq Instr] in
private theorem removeWidth (ordered : Bool) : Forward.Width (fun r : Collection.Dense.Edit.Request => r.remove ordered) 3 := by
  intro r
  by_cases h : r.i < r.n <;> simp only [Collection.Dense.Edit.Request.remove,h,↓reduceDIte] <;> exact ⟨rfl,rfl⟩

def remove (ordered : Bool) :=
  let bad := "an invalid index leaves every resident in place and the result vacant"
  if ordered then
    Raw.Contract.forwardWidth (rule "Collection.Dense.Edit.Request.remove true" dense
      "transfers the indexed resident and keeps the order of every other resident" bad held "suffix length"
      (fun r : Collection.Dense.Edit.Request => r.remove true) Collection.Dense.Edit.remove?) 3 (removeWidth true)
  else
    Raw.Contract.forwardWidth (rule "Collection.Dense.Edit.Request.remove false" dense
      "transfers the indexed resident and fills its position with the last one" bad held "constant"
      (fun r : Collection.Dense.Edit.Request => r.remove false) Collection.Dense.Edit.swapRemove?) 3 (removeWidth false)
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
def fill (wordCopy : Bool) :=
  Raw.Contract.forwardWidth (rule "BufferRepeat.Overwrite.Request.spec"
    "a vector with length ≤ capacity < 2^64, a word index and count, and a seed the checker allows copying and forgetting"
    "repeats the seed over the range, retaining any surrounding residents"
    "a gap or mathematical end past capacity leaves the vector and memory intact"
    "retains capacity and seed, accounting for any suffix trimmed before growth" "residents filled"
    (BufferRepeat.Overwrite.Request.spec (w:=wordCopy)) (BufferRepeat.Overwrite.read? wordCopy)) 4
    (fun _ => ⟨rfl,rfl⟩)
def extendTo (wordCopy : Bool) :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.BufferRepeat.Fill.Request.spec" "A vector with length ≤ capacity < 2^64, a target length and a copyable seed"
    "Appends copies up to the target, retaining a longer prefix unchanged"
    "Refuses a target above capacity without changing the vector"
    "Preserves the original residents, capacity, seed and memory" "number of appended residents"
    (BufferRepeat.Fill.Request.spec (wordCopy:=wordCopy)) (BufferRepeat.Fill.read? wordCopy)) 3 (by
      intro r
      change (BufferRepeat.Fill.Request.spec r).args.size = 3 ∧ (BufferRepeat.Fill.Request.spec r).out.size = 3
      unfold BufferRepeat.Fill.Request.spec
      split <;> exact ⟨rfl,rfl⟩)
def trim :=
  Raw.Contract.forward (rule "Vive.Core.Reference.Library.Compaction.Truncate.Request.spec"
    "A buffer of disposable residents and a requested prefix length"
    "Retains the prefix and releases the excess in order from front to back" "Always succeeds"
    "Retains capacity and the length input" "removed residents"
    Library.Compaction.Truncate.Request.spec Library.Compaction.Truncate.certify?) {width:=2,total:=true} (fun _ => rfl)
private def arguments (indexed : Bool) : Forward :=
  if indexed then {width:=3,copies:=[1]} else {width:=2}

omit [DecidableEq Instr] in
private theorem reservedFit (b : Bool) (r : Collection.Dense.Insert.Request) :
    (arguments b).fits (Collection.Dense.Insert.spec b r) := by
  cases b <;> simp only [Collection.Dense.Insert.spec,↓reduceIte,Bool.false_eq_true] <;> split <;> rfl

omit [DecidableEq Instr] in
private theorem ordinaryFit (b : Bool) (r : Collection.Dense.Insert.Request) :
    (arguments b).fits (Collection.Dense.Insert.ordinary b r) := by
  cases b <;> simp only [Collection.Dense.Insert.ordinary,↓reduceIte,Bool.false_eq_true]
  all_goals repeat' split
  all_goals rfl

def offer (indexed reserved : Bool) :=
  let input := "A vector with length ≤ capacity < 2^64 and an offered item"
  let success := if indexed then "Inserts the offer at the given boundary and shifts the suffix right"
                 else "Appends the offered item"
  let invalid := if indexed then "An index past the end refuses before allocation. " else ""
  let frame := "Consumes the offer on success. Refusal preserves all inputs. "
  if reserved then
    rule "Vive.Core.Reference.Library.Collection.Dense.Insert.spec" input success
      (invalid ++ "Refuses a full vector") (frame ++ "Capacity and memory stay unchanged.") "shifted residents"
      (Library.Collection.Dense.Insert.spec indexed)
      ((arguments indexed).inspect? (reservedFit indexed) (Library.Collection.Dense.Insert.reserved? indexed))
  else
    rule "Vive.Core.Reference.Library.Collection.Dense.Insert.ordinary" input success
      (invalid ++ "Refuses unrepresentable growth or denied allocation")
      (frame ++ "Tracks capacity and memory across geometric growth.") "shifted residents"
      (Library.Collection.Dense.Insert.ordinary indexed)
      ((arguments indexed).inspect? (ordinaryFit indexed) (Library.Collection.Dense.Insert.ordinary? indexed))
open Library.Collection.Dense.Batch in
def extend :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.Collection.Dense.Batch.Request.extend"
    "A valid vector and a slice of copyable elements with length below 2^64"
    "Appends the slice in order after the ordinary reserve for its length"
    "A length overflow or allocation denial keeps the vector"
    "Preserves the source and accounts for the capacity request" "constant" Request.extend extend?) 2
    (fun _ => ⟨rfl,rfl⟩)
open Library.Collection.Dense.Batch in
def pushSlice :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.Collection.Dense.Batch.Request.pushSlice"
    "A valid outer vector and a slice of copyable elements with length below 2^64"
    "Appends an independent row with capacity equal to the slice length"
    "Either refusal keeps the earlier rows. If outer growth refuses, releases the fresh row"
    "Preserves the source and accounts for both requests and cleanup" "constant" Request.pushSlice pushSlice?) 2
    (by
      intro r
      change (Request.pushSlice r).args.size = 2 ∧ (Request.pushSlice r).out.size = 2
      unfold Request.pushSlice Request.insertRow
      repeat' split
      all_goals exact ⟨rfl,rfl⟩)
open Library.Collection.Dense.Batch in
def assign :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.Collection.Dense.Batch.Request.assign"
    "A valid vector and a slice of copyable, forgettable elements with length below 2^64"
    "Replaces all residents with the slice. Equal lengths select an in-place copy"
    "A denied exact capacity request retains the vector"
    "Preserves the source and accounts for any capacity increase and clear" "cleared residents" Request.assign assign?) 2
    (by
      intro r
      change (Request.assign r).args.size = 2 ∧ (Request.assign r).out.size = 2
      unfold Request.assign
      repeat' split
      all_goals exact ⟨rfl,rfl⟩)
open Library.Collection.Dense.Batch in
def write :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.Collection.Dense.Batch.Window.spec"
    "A valid vector, an index and a slice of copyable, forgettable elements with length below 2^64"
    "Writes the slice at the index, preserving the prefix and any surviving suffix"
    "A gap, length overflow or insufficient capacity leaves the vector intact"
    "Preserves the source and capacity. Releases the replaced suffix on extension"
    "discarded residents" Window.spec write?) 3
    (fun _ => ⟨rfl,rfl⟩)
def clear :=
  Raw.Contract.forward (rule "Vive.Core.Reference.Library.Compaction.Truncate.clear"
    "A buffer of disposable residents"
    "Releases every item from front to back" "Always succeeds"
    "Returns the empty buffer at its original capacity" "removed residents"
    Library.Compaction.Truncate.clear Library.Compaction.Truncate.clear?) {width:=1,total:=true} (fun _ => rfl)
private def seeded := "A vector with length ≤ capacity < 2^64, a target length and a copyable seed"
private def refusal := "Refuses a denied growth before changing any resident or the capacity"
private def retained := "Preserves the prefix, spare capacity and seed. Accounts for allocations and releases."
def grow (w : Bool) :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.BufferRepeat.Resize.grow" seeded
    "Requests exact growth and fills the missing suffix with copies. A longer vector stays unchanged."
    refusal retained "added residents" (BufferRepeat.Resize.grow (w:=w) true) (BufferRepeat.Resize.grow? w)) 3
    (fun _ => ⟨rfl,rfl⟩)
def resize (w exactGrowth : Bool) :=
  let policy := if exactGrowth then "exact" else "geometric"
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.BufferRepeat.Resize.resize" seeded
    ("Releases the excess suffix in order, or requests " ++ policy ++ " growth before filling with copies")
    refusal retained "added or removed residents"
    (BufferRepeat.Resize.resize (w:=w) exactGrowth) (BufferRepeat.Resize.resize? w exactGrowth)) 3
    (by
      intro r
      change (BufferRepeat.Resize.resize exactGrowth r).args.size = 3 ∧
        (BufferRepeat.Resize.resize exactGrowth r).out.size = 3
      unfold BufferRepeat.Resize.resize
      split <;> exact ⟨rfl,rfl⟩)
def dedup :=
  project (model "Dedup.spec" "Removes consecutive duplicates (List.eraseReps)" "Always succeeds"
    "Retains the vector capacity and memory" "input length") (scalar 1) WordVector.Dedup.spec WordVector.Dedup.cases_
def dedupOwners :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.VectorDedup.Owners.spec"
    "An owner vector with representable vector and payload lengths"
    "Keeps the first allocation of each consecutive run of equal word sequences"
    "Always succeeds" "Retains vector capacity and releases later duplicates in input order"
    "input residents plus payload words" VectorDedup.Owners.spec VectorDedup.Owners.read?) 1 (fun _ => ⟨rfl,rfl⟩)
private def unchanged := "Preserves capacity and memory, including the release history"
def popIf :=
  rule "Vive.Core.Reference.Library.VectorPop.start" "A vector of arbitrary residents"
    "Transfers the original last resident and a decision holding the prefix"
    "Empty input returns the original vector" unchanged "constant" VectorPop.start VectorPop.start?
def popKeep :=
  rule "Vive.Core.Reference.Library.VectorPop.keep" "A decision with a vacant tail slot and a replacement"
    "Returns the prefix with the supplied resident appended"
    "Always succeeds" unchanged "constant" VectorPop.keep VectorPop.keep?
def popRemove :=
  rule "Vive.Core.Reference.Library.VectorPop.remove" "A decision holding the original prefix"
    "Returns the prefix. The caller retains the removed resident."
    "Always succeeds" unchanged "constant" VectorPop.remove VectorPop.remove?
def get : Registry
  | "vector_filled",[t] => some (BufferRepeat.Filled.method (t == .word))
  | "vector_init",[.word] => some (initAt false)
  | "vector_split_off",[.word] => some splitOff
  | "vector_len",[.word] => some (read .len "Returns the live item count")
  | "vector_capacity",[.word] => some (read .capacity "Returns the allocation capacity")
  | "vector_is_empty",[.word] => some (read .isEmpty "Returns 1 iff length is zero")
  | "vector_reserve",[.word] => some (capacity .reserve "Ensures room for the live items plus an additional count using geometric growth")
  | "vector_reserve_exact",[.word] => some (capacity .reserveExact "Ensures room for the live items plus an additional count using exact growth")
  | "vector_shrink_to",[.word] => some (capacity .shrinkTo "Shrinks the allocation without going below the length or the minimum")
  | "vector_shrink_to_fit",[.word] => some (capacity .shrinkToFit "Trims the allocation to the live length")
  | "vector_push",[_] => some (offer false false)
  | "vector_insert",[_] => some (offer true false)
  | "vector_push_reserved",[_] => some (offer false true)
  | "vector_insert_reserved",[_] => some (offer true true)
  | "vector_extend",[_] => some extend
  | "vector_push_slice",[_] => some pushSlice
  | "vector_assign",[_] => some assign
  | "vector_write_reserved",[_] => some write
  | "vector_remove",[_] => some (remove true)
  | "vector_truncate",[_] => some trim
  | "vector_clear",[_] => some clear
  | "vector_pop",[_] => some pop
  | "vector_pop_if",[_] => some popIf
  | "vector_pop_if_keep",[_] => some popKeep
  | "vector_pop_if_remove",[_] => some popRemove
  | "vector_swap_remove",[_] => some (remove false)
  | "vector_swap",[_] => some swap
  | "vector_append",[.word] => some append
  | "vector_fill_reserved",[t] => some (fill (t == .word))
  | "vector_extend_to",[t] => some (extendTo (t == .word))
  | "vector_grow_to",[t] => some (grow (t == .word))
  | "vector_resize_exact",[t] => some (resize (t == .word) true)
  | "vector_resize_copy",[t] => some (resize (t == .word) false)
  | "vector_dedup",[.word] => some dedup
  | "vector_dedup",[.owner] => some dedupOwners
  | _,_ => none

end Vive.Core.Reference.Library.WordVector.Methods
