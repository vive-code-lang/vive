-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Libraries.Report
import Vive.Core.Reference.Library.WordVector.Read.Reader
import Vive.Core.Reference.Library.Collection.Dense.Query
import Vive.Core.Reference.Library.WordVector.Edit.Reader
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
  | .find => "Returns Found with the first matching index, or Missing if the key never occurs"
  | .contains => "Returns Ok(true) exactly when the key occurs in the live prefix"

private def description (words : Bool) := if words then "word vector" else "vector"
private def elementName (words : Bool) := if words then "word" else "resident"
private def vectorInputs (words : Bool) :=
  [s!"A {description words} with live length ≤ backing capacity < 2^64, word scalar inputs and fresh outputs"]
private def vectorAssumptions := vectorInputs true

private def vectorMetadata (p : Checked) (proc : CheckedProc) : Option Value := do
  let boxed ← match proc.decl.args.map (fun s => (s.ty,s.live)) with
    | [(Ty.ref (.buf _),true),(.word,false),(.word,false)] => pure false
    | [(Ty.ref (.buf _),true),(.named ..,false)] => pure true
    | _ => none
  for (q,rule,name,claim) in [
      (Collection.Dense.Query.len,"S-LIBRARY-023","len","the length of the live prefix"),
      (.capacity,"S-LIBRARY-025","capacity","backing capacity, including spare cells"),
      (.isEmpty,"S-LIBRARY-027","is_empty","1 for an empty prefix and 0 otherwise")] do
    if let some d := q.certify? boxed p proc then
      let spec := proved ["Vive.Core.Reference.Library.Collection.Dense.Query.agrees",
        "Vive.Core.Reference.Library.Adapter.Implementation.executes"]
        ["Returns tag 0 and " ++ claim, "Preserves the vector view and the entire memory"]
        ["A shared vector with arbitrary residents and length ≤ capacity < 2^64"]
      return operation rule ("vector." ++ name) (withField spec "referenceInstructionBound" (encode (toString d.cost.fixed)))
  none

private def vectorRead (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Read.Query.all do
    if let some d := WordVector.Read.certify? p proc q then
      let ns := "Vive.Core.Reference.Library.WordVector."
      let search := ["Read.Certificate.read","Find.Certificate.finds","Buffer.first","Buffer.contains"]
      let spec := proved (search.map (ns ++ ·))
        [vectorReadClaim q,"Preserves the vector view, scalar snapshots and the entire memory, including allocation counters"]
        vectorAssumptions
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per earlier word"
      return operation "S-LIBRARY-027" ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorEditClaim (item : String) : WordVector.Edit.Operation → String × String
  | .pop => ("S-LIBRARY-023",s!"Removes and returns the final {item}, or refuses when the live prefix is empty")
  | .replace => ("S-LIBRARY-031","Returns the displaced word and changes exactly the selected slot")
  | .swap => ("S-LIBRARY-039",s!"Exchanges the two selected {item}s. An invalid index refuses before mutation")
  | .swapRemove => ("S-LIBRARY-028",s!"Returns the indexed {item} and fills its location from the final {item} of the original vector")
  | .release => ("S-LIBRARY-023","Consumes all live elements and releases the backing, returning Ok(0)")

private def vectorEdit (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Edit.Operation.all do
    if let some d := WordVector.Edit.certify? p proc q then
      let (rule,meaning) := vectorEditClaim (elementName words) q
      let extra := if q = .release then
          [if words then "Subtracts the backing capacity from held memory and preserves all other memory"
           else "Accounts for disposal of the backing and every live resident"]
        else ["Retains a valid owner with the same capacity, any scalar arguments and the entire memory",
              "Refusal returns Err(0) with the exact original owner"]
      let spec := proved ["Vive.Core.Reference.Library.WordVector.Edit.Certificate.edits",
        "Vive.Core.Reference.Library.WordVector.Edit.Operation.updated"] (meaning :: extra) (vectorInputs words)
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per live {elementName words}"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorCapacityClaim (item : String) : WordVector.Capacity.Operation → String
  | .reserve => s!"Makes room for the additional {item}s, choosing the larger of the required and geometric capacities when the latter fits"
  | .reserveExact => "Sets capacity to the larger of the current capacity and length plus the additional count"
  | .shrinkTo => "Shrinks to the larger of the requested minimum and live length if this reduces capacity"
  | .shrinkToFit => "Contracts capacity to live length"

private def vectorCapacity (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Capacity.Operation.public do
    if let some d := WordVector.Capacity.certify? p proc q then
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordVector.Capacity.Operation.preserves"]
        [vectorCapacityClaim (elementName words) q ++ s!" on success. Preserves every live {elementName words} and scalar input",
         "Gives the exact final allocation state. Refusal preserves the owner and held capacity",
         "An unrepresentable length-plus-additional count refuses before allocation"] (vectorInputs words)
      return operation "S-LIBRARY-023" ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode d.worker.cost.fixed))
  none

private def vectorInit (p : Checked) (proc : CheckedProc) : Option Value := do
  let c ← WordVector.Capacity.Init.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.valid",
    "Vive.Core.Reference.Library.WordVector.Capacity.Init.Request.zero"]
    ["Returns an empty vector with the requested capacity on success, Err(0) on allocator refusal, and the exact allocation history",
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
      let reply := if d.form.transfer then
          "Consumes the offer. Tag 0 carries zero on success. Tag 1 carries the original resident on refusal"
        else "Retains the offered item and returns (0, 0) on success or (1, 0) on refusal"
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordVector.Insert.Operation.added",
        "Vive.Core.Reference.Library.WordVector.Insert.Operation.refused"]
        [meaning,reply,"Preserves any index and returns the exact final owner and allocation state"]
        (vectorInputs d.form.words)
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per shifted {elementName d.form.words}"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorEraseClaim (item : String) : WordVector.Erase.Operation → String × String
  | .remove => ("S-LIBRARY-028",s!"Returns the indexed {item} and shifts the suffix left in order. An invalid index returns Err(0) with the original owner")
  | .truncate => ("S-LIBRARY-039","Keeps the prefix up to the requested length and retains the backing capacity")
  | .clear => ("S-LIBRARY-039",s!"Disposes every {item} and retains the backing capacity")

private def vectorErase (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Erase.Operation.all do
    if let some d := WordVector.Erase.certify? p proc q then
      let (rule,meaning) := vectorEraseClaim (elementName words) q
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordVector.Erase.Operation.retained"]
        [meaning,"Returns the exact final owner and allocator state, preserving all scalar arguments"] (vectorInputs words)
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per suffix {elementName words}"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorTransferClaim (item : String) : WordVector.Transfer.Operation → String × String
  | .append => ("S-LIBRARY-023",s!"Reserves sufficient space and appends the donor’s {item}s in order. The donor keeps its backing. A refused request preserves both owners")
  | .splitOff => ("S-LIBRARY-023","Retains the prefix at the cut and returns its ordered suffix in a new owner with exact capacity. Refusal preserves the source. A cut at the end returns an empty owner without allocation")

private def vectorTransfer (words : Bool) (p : Checked) (proc : CheckedProc) : Option Value := do
  for q in WordVector.Transfer.Operation.all do
    if let some d := WordVector.Transfer.certify? p proc q then
      let (rule,meaning) := vectorTransferClaim (elementName words) q
      let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
        "Vive.Core.Reference.Library.WordVector.Transfer.Request.sourceValid"]
        [meaning,"Returns the exact final owners and allocator state, preserving all scalar arguments"]
        (if q = .append then
           [s!"Two distinct owned {description words}s, each with length ≤ capacity < 2^64, and fresh outputs"]
         else vectorInputs words)
      let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per requested suffix {elementName words}"
      return operation rule ("vector." ++ q.name) (withField spec "referenceInstructionBound" (encode cost))
  none

private def vectorResize (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Resize.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordVector.Resize.resized"]
    ["Returns a valid vector of the requested length on success. Keeps the prefix and fills any new slots with the supplied word",
     "Refusal is possible only on growth, and preserves the original owner and held capacity"] vectorAssumptions
  let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per word of requested length change"
  let operationName := if d.exactGrowth then "vector.resize_exact" else "vector.resize"
  return operation "VC-007" operationName (withField spec "referenceInstructionBound" (encode cost))

private def vectorDedup (p : Checked) (proc : CheckedProc) : Option Value := do
  let d ← WordVector.Dedup.certify? p proc
  let spec := proved ["Vive.Core.Reference.Library.Adapter.Implementation.executes",
    "Vive.Core.Reference.Library.WordVector.Dedup.contents"]
    ["Collapses each run of adjacent equal words into one word, preserving order and the original capacity",
     "Always returns Ok(0) with a valid owner and the exact initial allocator state"] vectorAssumptions
  let cost := s!"{d.worker.cost.fixed} + {d.worker.cost.rate} per original word"
  return operation "VC-007" "vector.dedup" (withField spec "referenceInstructionBound" (encode cost))

def vector? (p : Checked) (proc : CheckedProc) : Option Value :=
  match proc.decl.args.head?.map (fun s => s.ty) with
  | some (Ty.ref (.buf e)) => vectorMetadata p proc <|> (if e == .word then vectorRead p proc else none)
  | some (Ty.buf .word) => vectorEdit true p proc <|> vectorCapacity true p proc <|> vectorInsert p proc <|> vectorErase true p proc <|> vectorTransfer true p proc <|> vectorResize p proc <|> vectorDedup p proc
  | some (Ty.buf _) => vectorTransfer false p proc <|> vectorCapacity false p proc <|> vectorErase false p proc <|> vectorEdit false p proc <|> vectorInsert p proc
  | some Ty.word => vectorInit p proc
  | _ => none

end Vive.Compiler.Coverage.Libraries
