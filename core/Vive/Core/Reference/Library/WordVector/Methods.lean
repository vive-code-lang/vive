-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Forward
import Vive.Core.Reference.Library.Collection.Dense.Edit.Remove
import Vive.Core.Reference.Library.WordVector.Edit.Reader
import Vive.Core.Reference.Library.WordVector.Capacity.Init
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
import Vive.Core.Reference.Library.VectorPop

/-! Raw vector operations projected from their sequence
    models, with exact preflight and storage outcomes. -/
namespace Vive.Core.Reference.Library.WordVector.Methods
open Adapter Adapter.Raw

variable [DecidableEq Instr]

def initAt (capacityFirst : Bool) : Raw.Contract :=
  let c := WordVector.Capacity.Init.plan capacityFirst
  rule "Vive.Core.Reference.Library.WordVector.Capacity.Init.plan"
    "Any requested capacity" "Creates an empty vector with the requested capacity. Zero succeeds without an allocation attempt"
    "Refuses denied allocation, with no owner published" "Preserves the capacity argument and tracks the allocation request"
    "constant" c.spec c.certify?
private def dense (words : Bool) :=
  if words then "a word vector with length ≤ capacity < 2^64"
  else "arbitrary vector residents with length ≤ capacity < 2^64"
private def held := "retains the capacity, scalar inputs and memory"
private def bad := "an invalid index leaves every resident in place and the result vacant"
def edit (q : WordVector.Edit.Operation) (words : Bool) :=
  let (success,refusal,frame) := match q with
    | .pop => ("transfers the last resident and retains the earlier ones",
        "an empty vector leaves the result vacant",held)
    | .swap => ("exchanges the indexed residents, including a swap with itself",
        "an index outside the live sequence leaves every resident in place",held)
    | .swapRemove => ("transfers the indexed resident and fills its position with the last one",bad,held)
    | .release => ("releases all residents and the backing","Always succeeds",
        "Consumes the owner and accounts for every release")
  rule "WordVector.Edit.Operation.spec" (dense (q.displaces && words)) success refusal frame "constant"
    (q.spec words) (WordVector.Edit.direct? q words)
def remove (words : Bool) :=
  rule "Collection.Dense.Edit.Request.remove" (dense words)
    "transfers the indexed resident and keeps the order of every other resident" bad held "suffix length"
    (Collection.Dense.Edit.selected (w:=words)) (Collection.Dense.Edit.remove? words)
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
open Library.Collection.Dense in
private def offered? (grow indexed : Bool) (p : Checked) (proc : CheckedProc) :
    Option (Implementation (Insert.offer grow indexed) p proc) :=
  match grow with
  | true => Insert.offer? true indexed p proc
  | false => (Insert.reserved? indexed p proc).orElse fun _ => Insert.offer? false indexed p proc

def insertion (grow indexed : Bool) (word := false) : Raw.Contract :=
  let input := "A vector with length ≤ capacity < 2^64 and an offered " ++ if word then "word" else "item"
  let success := if indexed then "Inserts the offer at the given boundary and shifts the suffix right"
                 else "Appends the offered item"
  let invalid := if indexed then "An index past the end refuses before allocation. " else ""
  let failure := if grow then "Refuses unrepresentable growth or denied allocation" else "Refuses a full vector"
  let effect := if grow then "Tracks capacity and memory across geometric growth." else "Capacity and memory stay unchanged."
  let model := "Vive.Core.Reference.Library.Collection.Dense.Insert." ++ if grow then "ordinary" else "spec"
  rule model input success (invalid ++ failure)
    ("Retains any index and consumes the offer on success. Refusal preserves all inputs. " ++ effect) "shifted residents"
    (Library.Collection.Dense.Insert.offer grow indexed) (offered? grow indexed)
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
private def retained := "Preserves the prefix, spare capacity, length argument and seed. Accounts for allocations and releases."
def grow (w : Bool) :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.BufferRepeat.Resize.grow" seeded
    "Requests exact growth and fills the missing suffix with copies. A longer vector stays unchanged."
    refusal retained "added residents" (BufferRepeat.Resize.grow (w:=w) true) (BufferRepeat.Resize.grow? w)) 3
    (fun _ => ⟨rfl,rfl⟩)
def resize (w exactGrowth : Bool) :=
  let policy := if exactGrowth then "exact" else "geometric"
  rule "Vive.Core.Reference.Library.BufferRepeat.Resize.resize" seeded
    ("Sets the live length to the requested value. Releases the excess suffix in order, or requests " ++ policy ++ " growth before filling with copies")
    refusal retained "added or removed residents"
    (BufferRepeat.Resize.resize (w:=w) exactGrowth) (BufferRepeat.Resize.resize? w exactGrowth)
def dedup :=
  Raw.Contract.forwardWidth (rule "Vive.Core.Reference.Library.WordVector.Dedup.spec"
    "A word buffer with length ≤ capacity < 2^64"
    "Removes consecutive duplicates (List.eraseReps)" "Always succeeds"
    "Retains the vector capacity and memory" "input length"
    WordVector.Dedup.spec WordVector.Dedup.Compact.read?) 1 (fun _ => ⟨rfl,rfl⟩)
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
  | "vector_push",[_] => some (insertion true false)
  | "vector_insert",[_] => some (insertion true true)
  | "vector_push_reserved",[_] => some (insertion false false)
  | "vector_insert_reserved",[_] => some (insertion false true)
  | "vector_extend",[_] => some extend
  | "vector_push_slice",[_] => some pushSlice
  | "vector_assign",[_] => some assign
  | "vector_write_reserved",[_] => some write
  | "vector_remove",[t] => some (remove (t == .word))
  | "vector_truncate",[_] => some trim
  | "vector_clear",[_] => some clear
  | "vector_pop",[t] => some (edit .pop (t == .word))
  | "vector_pop_if",[_] => some popIf
  | "vector_pop_if_keep",[_] => some popKeep
  | "vector_pop_if_remove",[_] => some popRemove
  | "vector_swap_remove",[t] => some (edit .swapRemove (t == .word))
  | "vector_swap",[_] => some (edit .swap false)
  | "vector_fill_reserved",[t] => some (fill (t == .word))
  | "vector_extend_to",[t] => some (extendTo (t == .word))
  | "vector_grow_to",[t] => some (grow (t == .word))
  | "vector_resize_exact",[t] => some (resize (t == .word) true)
  | "vector_resize_copy",[t] => some (resize (t == .word) false)
  | "vector_dedup",[.word] => some dedup
  | "vector_dedup",[.owner] => some dedupOwners
  | _,_ => none

end Vive.Core.Reference.Library.WordVector.Methods
