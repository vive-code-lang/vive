-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Edit.Reader

/-! S-LIBRARY-023/028/031/039. Checked allocation-free edits preserve
    the caller’s scalar values. Release consumes the entire owner. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def editContract (q : Edit.Operation) : Contract where
  parameters := [(if q = .release then .take else .edit,collection.resource)] ++ match q with
    | .replace => [(.value,named "Count"),(.value,named "Value")]
    | .swap => [(.value,named "Count"),(.value,named "Count")]
    | .swapRemove => [(.value,named "Count")]
    | _ => []
  result := match q with
    | .release => .result (named "Done") (named "Done")
    | .swap => .result (named "Done") (named "Refused")
    | _ => .result (named "Value") (named "Empty")

abbrev EditCertificate (s : Supplied.Snapshot) (root : String) (q : Edit.Operation) :=
  collection.Implementation s root (editContract q) (fun p proc => Edit.Certificate p proc q)

def inspectEdit (t : Supplied.Translation s root) (q : Edit.Operation) : Result (EditCertificate s root q) :=
  collection.inspect t q.name (editContract q) (fun p proc => Edit.certify? p proc q)

def certifyEdit (s : Supplied.Snapshot) (root : String) (q : Edit.Operation) : Result (EditCertificate s root q) := do
  inspectEdit (← Supplied.certify s root) q

theorem EditCertificate.edit (c : EditCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.vec.len) (r.args q.arity) r.mem true
      (q.output r) (q.memory r) := c.entry.resultAt (Edit.Certificate.edits c.worker r)

/-- Any invalid index, or a pop on an empty vector, returns the
    original owner together with Err(0) and unchanged memory. -/
theorem EditCertificate.refusal (c : EditCertificate s root q) (r : Request) (no : q.ok r = false) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.vec.len) (r.args q.arity) r.mem true
      (r.output q.arity (some r.vec) false 0) r.mem := by
  obtain ⟨same,val,m⟩ := q.rejected r no
  simpa [Edit.Operation.output,no,same,val,m] using c.edit r

/-- Replacement returns the displaced word, writing only the requested
    live slot. Length, capacity and both scalar arguments survive. -/
theorem EditCertificate.replace (c : EditCertificate s root .replace) (r : Request) (hit : r.a.toNat < r.vec.len) :
    let next := r.vec.replace r.a.toNat r.b
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.vec.len) (r.args .two) r.mem true
      (r.output .two (some next) true (r.vec.get r.a.toNat)) r.mem ∧
    next.Valid ∧ next.len = r.vec.len ∧ next.cap = r.vec.cap ∧
    ∀ j, next.items[j]? = if r.a.toNat = j then some r.b else r.vec.items[j]? := by
  refine ⟨?_,r.valid.replace ..,Buffer.replace_len ..,rfl,fun j => Buffer.replaced hit j r.b⟩
  simpa [Edit.Operation.arity,Edit.Operation.output,Edit.Operation.ok,Edit.Operation.owner,Edit.Operation.value,
    Edit.Operation.update,Edit.Operation.observed,Edit.Operation.memory,hit] using c.edit r

/-- Swap-removal publishes the original word, fills its slot from
    the end and preserves all other words in the shortened prefix. -/
theorem EditCertificate.swapRemove (c : EditCertificate s root .swapRemove) (r : Request) (hit : r.a.toNat < r.vec.len) :
    let next := r.vec.swapRemove r.a.toNat
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.vec.len) (r.args .one) r.mem true
      (r.output .one (some next) true (r.vec.get r.a.toNat)) r.mem ∧
    next.Valid ∧ next.len = r.vec.len-1 ∧ next.cap = r.vec.cap ∧
    ∀ j < r.vec.len-1, next.get j = if j = r.a.toNat then r.vec.back else r.vec.get j := by
  refine ⟨?_,(r.valid.swap ..).pop,by simp [Buffer.swapRemove],rfl,fun _ h => Buffer.removed hit h⟩
  simpa [Edit.Operation.arity,Edit.Operation.output,Edit.Operation.ok,Edit.Operation.owner,Edit.Operation.value,
    Edit.Operation.update,Edit.Operation.observed,Edit.Operation.memory,hit] using c.edit r

end ViveProofs.Libraries.WordVector
