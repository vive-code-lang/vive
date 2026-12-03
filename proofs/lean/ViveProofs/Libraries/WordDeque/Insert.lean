-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Insert.Reader

/-! S-LIBRARY-030/040. Endpoint pushes and ordered insertion grow
    before moving resident words. The shift traverses only the shorter
    side of an interior insertion. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def insertContract (q : Insert.Operation) : Contract where
  parameters := [(.edit,collection.resource)] ++ (if q = .insert then [(.value,named "Count")] else []) ++
    [(.value,named "Value")]
  result := .result (named "Done") (named "Refused")

abbrev InsertCertificate (s : Supplied.Snapshot) (root : String) (q : Insert.Operation) :=
  collection.Implementation s root (insertContract q) (fun p proc => Insert.Certificate p proc q)

def inspectInsert (t : Supplied.Translation s root) (q : Insert.Operation) : Result (InsertCertificate s root q) :=
  collection.inspect t q.name (insertContract q) (fun p proc => Insert.certify? p proc q)

def certifyInsert (s : Supplied.Snapshot) (root : String) (q : Insert.Operation) :
    Result (InsertCertificate s root q) := do inspectInsert (← Supplied.certify s root) q


theorem InsertCertificate.insert (c : InsertCertificate s root q) (r : Request) :
    let o := q.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.units r)) (r.args false q.arity) r.mem true
      (r.output q.arity (some o.deq.owner) (if o.ok then some 0 else none)) o.mem :=
  c.entry.resultAt (c.worker.worker.executes r)

theorem InsertCertificate.ordered (c : InsertCertificate s root q) (r : Request) (ok : (q.result r).ok) :
    let o := q.result r
    let i := q.index r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.units r)) (r.args false q.arity) r.mem true
      (r.output q.arity (some o.deq.owner) (some 0)) o.mem ∧
      i ≤ r.deq.len ∧ o.deq.Valid ∧ o.deq.len = r.deq.len+1 ∧ o.deq.items = r.deq.items.insertIdx i (q.word r) :=
  ⟨by simpa [ok] using c.insert r,q.added r ok⟩

theorem InsertCertificate.refusal (c : InsertCertificate s root q) (r : Request) (h : (q.result r).ok = false) :
    let m := (q.result r).mem
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.units r)) (r.args false q.arity) r.mem true
      (r.output q.arity (some r.deq.owner) none) m ∧ m.held = r.mem.held := by
  obtain ⟨same,held⟩ := q.denied r h
  exact ⟨by simpa [h,same] using c.insert r,held⟩

theorem InsertCertificate.invalid (c : InsertCertificate s root .insert) (r : Request) (bad : r.deq.len < r.a.toNat) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .two) r.mem true
      (r.output .two (some r.deq.owner) none) r.mem := by
  have no : ¬Insert.Operation.insert.valid r := Nat.not_le.mpr bad
  have zero : Insert.Operation.insert.units r = 0 := by rw [Insert.Operation.distance]; omega
  simpa [Insert.Operation.result,Insert.Operation.arity,no,zero,Reserve.stay,Library.Adapter.Cost.bound] using c.insert r

end ViveProofs.Libraries.WordDeque
