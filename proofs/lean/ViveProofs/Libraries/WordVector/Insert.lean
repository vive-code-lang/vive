-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Insert.Reader

/-! S-LIBRARY-023/028. Push and insert allocate after index validation.
    The selected insertion loop shifts the suffix in order. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def insertContract (q : Insert.Operation) : Contract where
  parameters := [(.edit,collection.resource)] ++ (if q = .push then [] else [(.value,named "Count")]) ++ [(.value,named "Value")]
  result := .result (named "Done") (named "Refused")

abbrev InsertCertificate (s : Supplied.Snapshot) (root : String) (q : Insert.Operation) :=
  collection.Implementation s root (insertContract q) (fun p proc => Insert.Certificate p proc q)

def inspectInsert (t : Supplied.Translation s root) (q : Insert.Operation) : Result (InsertCertificate s root q) :=
  collection.inspect t q.name (insertContract q) (fun p proc => Insert.certify? p proc q)

def certifyInsert (s : Supplied.Snapshot) (root : String) (q : Insert.Operation) :
    Result (InsertCertificate s root q) := do inspectInsert (← Supplied.certify s root) q


theorem InsertCertificate.insert (c : InsertCertificate s root q) (r : Request) :
    let o := q.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.distance r)) (r.args q.arity) r.mem true
      (r.output q.arity (some o.vec) o.ok 0) o.mem := c.entry.resultAt (c.worker.worker.executes r)

theorem InsertCertificate.ordered (c : InsertCertificate s root q) (r : Request) (h : (q.result r).ok) :
    let o := q.result r
    let i := q.index r
    let xs := r.vec.items.toList
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.distance r)) (r.args q.arity) r.mem true
      (r.output q.arity (some o.vec) true 0) o.mem ∧
    o.vec.Valid ∧ i ≤ r.vec.len ∧ o.vec.len = r.vec.len+1 ∧ o.vec.items.toList = xs.take i ++ q.value r :: xs.drop i :=
  ⟨by simpa [h] using c.insert r,Insert.Operation.added h⟩

theorem InsertCertificate.invalid (c : InsertCertificate s root .insert) (r : Request) (bad : r.a.toNat > r.vec.len) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args .two) r.mem true
      (r.output .two (some r.vec) false 0) r.mem := by
  simpa [Insert.Operation.distance,Insert.Operation.arity,Insert.Operation.result,Insert.Operation.index,
    Capacity.stay,Nat.not_le.mpr bad,Nat.sub_eq_zero_of_le (Nat.le_of_lt bad),Library.Adapter.Cost.bound] using c.insert r

end ViveProofs.Libraries.WordVector
