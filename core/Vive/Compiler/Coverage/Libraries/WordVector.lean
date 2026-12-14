-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.Collection.Dense.Query
import Vive.Core.Reference.Library.WordVector.Edit.Reader
import Vive.Core.Reference.Library.Collection.Indexed
import Vive.Core.Reference.Library.WordVector.Capacity.Reader
import Vive.Core.Reference.Library.WordVector.Capacity.Init
import Vive.Core.Reference.Library.WordVector.Insert.Reader
import Vive.Core.Reference.Library.WordVector.Erase.Reader
import Vive.Core.Reference.Library.WordVector.Transfer.Reader
import Vive.Core.Reference.Library.WordVector.Resize.Reader
import Vive.Core.Reference.Library.WordVector.Dedup.Reader

namespace Vive.Compiler.Coverage.Libraries
open Core Reference.Library ProofReport
open JsonOutput (Value encode)

private def vectorReadClaim : WordVector.Read.Query → String
  | .find .pair => "Returns Found with the first matching index, or Missing if the key never occurs"
  | .find .result => "Tag 0 carries the first matching index, or tag 1 carries zero if the key never occurs"
  | .find .optional => "Tag 1 carries the first matching index, or tag 0 alone if the key never occurs"
  | .contains none => "Returns one if the key occurs in the live prefix and zero otherwise"
  | .contains (some .optional) => "Tag 1 carries one if the key occurs in the live prefix and zero otherwise"
  | .contains _ => "Returns Ok(true) exactly when the key occurs in the live prefix"

private def description (words : Bool) := if words then "word vector" else "vector"
private def elementName (words : Bool) := if words then "word" else "resident"
private def vectorInputs (words : Bool) :=
  [s!"A {description words} with live length ≤ backing capacity < 2^64, word scalar inputs and fresh outputs"]
private def vectorAssumptions := vectorInputs true

private def vectorMetadata (p : Checked) (proc : CheckedProc) : Option Value := do
  let format ← match proc.decl.args.map (fun s => (s.ty,s.live)) with
    | [(Ty.ref (.buf _),true),(.word,false),(.word,false)] => pure Collection.Dense.Edit.Format.pair
    | [(Ty.ref (.buf _),true),(.named name _,false)] => pure ((Collection.Dense.Edit.Format.sum? p name).getD .result)
    | _ => none
  for (q,rule,name,claim) in [
      (Collection.Dense.Query.len,"S-LIBRARY-023","len","the length of the live prefix"),
      (.capacity,"S-LIBRARY-025","capacity","backing capacity, including spare cells"),
      (.isEmpty,"S-LIBRARY-027","is_empty","1 for an empty prefix and 0 otherwise")] do
    if let some d := q.certify? format p proc then
      let tag := if format == .optional then 1 else 0
      let spec := proved ["Vive.Core.Reference.Library.Collection.Dense.Query.agrees",
        executionTheorem]
        [s!"Returns tag {tag} and {claim}", "Preserves the vector view and the entire memory"]
        ["A shared vector with arbitrary residents and length ≤ capacity < 2^64"]
      return operation rule ("vector." ++ name) (withField spec "referenceInstructionBound" (encode (toString d.cost.fixed)))
  none

private def vectorRead (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Read.certify? p proc
  let ns := "Vive.Core.Reference.Library.WordVector."
  let search := ["Read.Certificate.read","Find.Certificate.finds","Buffer.first","Buffer.contains"]
  let spec := proved (search.map (ns ++ ·))
    [vectorReadClaim d.query,"Preserves the vector view, scalar snapshots and the entire memory, including allocation counters"]
    vectorAssumptions
  return linearBound "S-LIBRARY-027" ("vector." ++ d.query.name) spec d.worker.cost "earlier word"

private def refusal (k : Collection.Dense.Edit.Format) :=
  if k == .optional then "tag 0 without a payload" else "Err(0)"

private def retained (k : Collection.Dense.Edit.Format) :=
  ["Retains a valid owner with the same capacity, any scalar arguments and the entire memory",
   s!"Refusal returns {refusal k} with the exact original owner"]

private def vectorReplace (p : Checked) (proc : CheckedProc) : Option Value := do
  let (t,(item,true)::out) ← Collection.Dense.Edit.receiver? proc 1 | none
  guard (item == t)
  let words := t == .word
  for form in Collection.Dense.Edit.replies words out do
    let report (op effect : String) (extra : List String) (cost : Adapter.Cost) :=
      let spec := proved [executionTheorem,"Vive.Core.Reference.Library.Collection.Sequence.exchange_exact"]
        (effect :: extra) (vectorInputs words)
      linearBound "S-LIBRARY-031" ("vector." ++ op) spec cost s!"live {elementName words}"
    if let some d := Collection.Indexed.replace? words form.format p proc then
      return report "replace" s!"Returns the displaced {elementName words} and changes exactly the selected slot" (retained form.format) d.cost
    let change := Collection.Indexed.changes false words p
    if let some d := form.format.read? (flow:=.status) change (fun _ _ => ⟨_,rfl⟩) proc then
      return report "exchange" "Exchanges the indexed resident with the live item"
        ["Preserves the index, capacity and entire memory",
         s!"Refusal returns {refusal form.format} with the original vector and item"] d.cost
    if form.format == .result then
      if let some d := form.format.read? (flow:=.exchange) change (fun _ _ => ⟨_,rfl⟩) proc then
        return report "exchange" "Tag 0 carries the displaced resident and the incoming item fills exactly that slot"
          ["Tag 1 returns the incoming item with the original vector",
           "Both exits consume the item slot, preserving the index, capacity and entire memory"] d.cost
  none

private def vectorEditClaim (item done : String) : WordVector.Edit.Operation → String × String
  | .pop => ("S-LIBRARY-023",s!"Removes and returns the final {item}, or refuses when the live prefix is empty")
  | .swap => ("S-LIBRARY-039",s!"Exchanges the two selected {item}s. An invalid index refuses before mutation")
  | .swapRemove => ("S-LIBRARY-028",s!"Returns the indexed {item} and fills its location from the final {item} of the original vector")
  | .release => ("S-LIBRARY-023",s!"Consumes all live elements and releases the backing, returning {done}")

private def statusName (f : Collection.Dense.Edit.Format) :=
  if f == .optional then "tag 1 carrying zero" else "Ok(0)"

private def vectorEdit (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Edit.Operation.all do
    if let some d := WordVector.Edit.certify? p proc q then
      let (rule,meaning) := vectorEditClaim (elementName words) (statusName d.form.format) q
      let extra := if q = .release then
          [if words then "Subtracts the backing capacity from held memory and preserves all other memory"
           else "Accounts for disposal of the backing and every live resident"]
        else retained d.form.format
      let spec := proved ["Vive.Core.Reference.Library.WordVector.Edit.Certificate.edits",
        "Vive.Core.Reference.Library.WordVector.Edit.Operation.updated"] (meaning :: extra) (vectorInputs words)
      return linearBound rule ("vector." ++ q.name) spec d.worker.cost s!"live {elementName words}"
  none

private def vectorCapacityClaim (item : String) : WordVector.Capacity.Operation → String
  | .reserve => s!"Makes room for the additional {item}s, choosing the larger of the required and geometric capacities when the latter fits"
  | .reserveExact => "Sets capacity to the larger of the current capacity and length plus the additional count"
  | .shrinkTo => "Shrinks to the larger of the requested minimum and live length if this reduces capacity"
  | .shrinkToFit => "Contracts capacity to live length"

private def vectorCapacity (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Capacity.Operation.public do
    if let some d := WordVector.Capacity.certify? p proc q then
      let spec := proved [executionTheorem,
        "Vive.Core.Reference.Library.WordVector.Capacity.Operation.preserves"]
        [vectorCapacityClaim (elementName words) q ++ s!" on success. Preserves every live {elementName words} and scalar input",
         "Gives the exact final allocation state. Refusal preserves the owner and held capacity",
         "An unrepresentable length-plus-additional count refuses before allocation"] (vectorInputs words)
      return operation "S-LIBRARY-023" ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode d.worker.cost.fixed))
  none

private def vectorInit (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordVector.Capacity.Init.certify? p proc
  let spec := proved [executionTheorem,
    "Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.valid",
    "Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.zero"]
    [s!"Returns an empty vector with the requested capacity on success, {refusal c.format} on allocator refusal, and the exact allocation history",
     "Zero capacity succeeds without an allocation attempt. The caller retains the requested capacity word"]
    ["One word capacity and a fresh result slot"]
  return operation "S-LIBRARY-023" "vector.init" (withField spec "referenceInstructionBound" (encode c.worker.cost.fixed))

private def vectorInsertClaim (q : WordVector.Insert.Operation) : String × String :=
  let (rule,success) := if q.indexed then
      ("S-LIBRARY-028","Places the item at the index and shifts the suffix in order. An invalid index refuses before allocation.")
    else ("S-LIBRARY-023","Appends the item on success.")
  let space := if q.grow then " Refused growth preserves the original owner"
    else " Refuses a full vector. Capacity and memory stay unchanged"
  (rule,success ++ space)

private def vectorInsert (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Insert.Operation.all do
    if let some d := WordVector.Insert.certify? p proc q then
      let (rule,meaning) := vectorInsertClaim q
      let reply := if d.form.format == .pair then
          "Retains the offered item and returns (0, 0) on success or (1, 0) on refusal"
        else
          let success := if d.form.format == .optional then "has no payload" else "carries zero"
          s!"Consumes the offer. Tag 0 {success} on success. Tag 1 carries the original resident on refusal"
      let spec := proved [executionTheorem,
        "Vive.Core.Reference.Library.WordVector.Insert.Operation.added",
        "Vive.Core.Reference.Library.WordVector.Insert.Operation.refused"]
        [meaning,reply,"Preserves any index and returns the exact final owner and allocation state"]
        (vectorInputs d.form.scalar)
      return linearBound rule ("vector." ++ q.name) spec d.worker.cost s!"shifted {elementName d.form.scalar}"
  none

private def vectorEraseClaim (item missing : String) : WordVector.Erase.Operation → String × String
  | .remove => ("S-LIBRARY-028",s!"Returns the indexed {item} and shifts the suffix left in order. An invalid index returns {missing} with the original owner")
  | .truncate => ("S-LIBRARY-039","Keeps the prefix up to the requested length and retains the backing capacity")
  | .clear => ("S-LIBRARY-039",s!"Disposes every {item} and retains the backing capacity")

private def vectorErase (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Erase.Operation.all do
    if let some d := WordVector.Erase.certify? p proc q then
      let (rule,meaning) := vectorEraseClaim (elementName words) (refusal d.form.format) q
      let spec := proved [executionTheorem,
        "Vive.Core.Reference.Library.WordVector.Erase.Operation.retained"]
        [meaning,"Returns the exact final owner and allocator state, preserving all scalar arguments"] (vectorInputs words)
      return linearBound rule ("vector." ++ q.name) spec d.worker.cost s!"suffix {elementName words}"
  none

private def vectorTransferClaim (item : String) : WordVector.Transfer.Operation → String × String
  | .append => ("S-LIBRARY-023",s!"Reserves sufficient space and appends the donor’s {item}s in order. The donor keeps its backing. A refused request preserves both owners")
  | .splitOff => ("S-LIBRARY-023","Retains the prefix at the cut and returns its ordered suffix in a new owner with exact capacity. Refusal preserves the source. A cut at the end returns an empty owner without allocation")

private def vectorTransfer (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Transfer.Operation.all do
    if let some d := WordVector.Transfer.certify? p proc q then
      let (rule,meaning) := vectorTransferClaim (elementName words) q
      let reply := if q == .splitOff && d.format == .optional then ". Tag 1 carries the new owner, tag 0 has no payload" else ""
      let spec := proved [executionTheorem,
        "Vive.Core.Reference.Library.WordVector.Transfer.Request.sourceValid"]
        [meaning ++ reply,"Returns the exact final owners and allocator state, preserving all scalar arguments"]
        (if q = .append then
           [s!"Two distinct owned {description words}s, each with length ≤ capacity < 2^64, and fresh outputs"]
         else vectorInputs words)
      return linearBound rule ("vector." ++ q.name) spec d.worker.cost s!"requested suffix {elementName words}"
  none

private def vectorResize (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Resize.certify? p proc
  let item := elementName d.form.scalar
  let spec := proved [executionTheorem,
    "Vive.Core.Reference.Library.WordVector.Resize.resized"]
    [s!"Returns a valid vector of the requested length on success. Keeps the prefix and fills any new slots with the supplied {item}",
     "Refusal is possible only on growth, and preserves the original owner and held capacity"] (vectorInputs d.form.scalar)
  let operationName := if d.exactGrowth then "vector.resize_exact" else "vector.resize"
  return linearBound "VC-007" operationName spec d.worker.cost s!"{item} of requested length change"

private def vectorRelease (p : Checked) (proc : CheckedProc) : Option Value := do
  let (_,[(Ty.named ..,false)]) ← Collection.Dense.Edit.receiver? proc 0 | none
  let c := Collection.Dense.releasing p
  for f in Collection.Dense.Edit.Format.sums do
    if let some d := f.read? (flow:=.offer) c (fun _ _ => ⟨_,rfl⟩) proc then
      let ns := "Vive.Core.Reference.Library.Collection.Handle."
      let done := if f == .optional then "tag 0 without a payload" else "Ok(0)"
      let spec := proved [executionTheorem,ns ++ "dispose",ns ++ "retain"]
        [s!"If empty, releases the backing and returns {done}",
         "Otherwise tag 1 carries the original vector with its full contents, capacity and memory unchanged"]
        ["An owned vector with length below 2^64 and a vacant reply slot"]
      return operation "S-LIBRARY-023" "vector.release_empty" (withField spec "referenceInstructionBound" (encode d.cost.fixed))
  none

private def vectorDedup (p : Checked) (proc : CheckedProc) : Option Value := do
  let (t,out) ← Collection.Dense.Edit.receiver? proc 0
  for form in Collection.Dense.Edit.replies false out do
    let done := statusName form.format
    match t with
    | .word =>
      if let some d := WordVector.Dedup.words? p proc form.format then
        let spec := proved [executionTheorem,"Vive.Core.Reference.Library.WordVector.Dedup.contents"]
          ["Collapses each run of adjacent equal words into one word, preserving order and the original capacity",
           s!"Always returns {done} with a valid owner and the exact initial allocator state"] vectorAssumptions
        return linearBound "VC-007" "vector.dedup" spec d.cost "original word"
    | .owner =>
      if let some d := WordVector.Dedup.owners? p proc form.format then
        let ns := "Vive.Core.Reference.Library.VectorDedup.Owners."
        let spec := proved [executionTheorem,ns ++ "contents",ns ++ "accounted",ns ++ "releases"]
          ["Keeps the first allocation of each consecutive run of equal word sequences",
           s!"Returns {done}, retaining vector capacity and releasing later duplicates in input order"]
          ["An owner vector with representable vector and payload lengths"]
        return linearBound "VC-007" "vector.dedup" spec d.cost "input resident or payload word"
    | _ => break
  none

def vector? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.buf e)) => vectorMetadata p proc <|> (if e == .word then vectorRead p proc else none)
  | some (Ty.buf elem) =>
    let words := elem == .word
    vectorEdit words p proc <|> vectorCapacity words p proc <|> vectorReplace p proc <|>
      vectorInsert p proc <|> vectorErase words p proc <|> vectorTransfer words p proc <|>
      vectorResize p proc <|> vectorDedup p proc <|> vectorRelease p proc
  | some Ty.word => vectorInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
