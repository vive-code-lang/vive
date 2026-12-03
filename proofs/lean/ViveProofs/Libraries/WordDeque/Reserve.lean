-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Reserve.Reader

/-! S-LIBRARY-038. Reservation preserves every logical word while
    moving at most one wrapped run. Refusal preserves custody,
    occupancy and held memory. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def reserveContract (_ : Reserve.Operation) : Contract where
  parameters := [(.edit,collection.resource),(.value,named "Count")]
  result := .result (named "Done") (named "Refused")

abbrev ReserveCertificate (s : Supplied.Snapshot) (root : String) (q : Reserve.Operation) :=
  collection.Implementation s root (reserveContract q) (fun p proc => Reserve.Certificate p proc q)

def inspectReserve (t : Supplied.Translation s root) (q : Reserve.Operation) : Result (ReserveCertificate s root q) :=
  collection.inspect t q.name (reserveContract q) (fun p proc => Reserve.certify? p proc q)

def certifyReserve (s : Supplied.Snapshot) (root : String) (q : Reserve.Operation) :
    Result (ReserveCertificate s root q) := do inspectReserve (← Supplied.certify s root) q


theorem ReserveCertificate.reserve (c : ReserveCertificate s root q) (r : Request) :
    let o := q.result r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some o.deq.owner) (if o.ok then some 0 else none)) o.mem ∧
      Reserve.Preserves r o ∧ (o.ok → r.deq.len+r.a.toNat ≤ o.deq.cap) :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),Reserve.preserves r q.exactly,fun h => Reserve.reserved h⟩

theorem ReserveCertificate.exactCapacity (c : ReserveCertificate s root .exact) (r : Request)
    (ok : (Reserve.result r true).ok) :
    let o := Reserve.result r true
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some o.deq.owner) (some 0)) o.mem ∧
      o.deq.Valid ∧ o.deq.items = r.deq.items ∧ o.deq.cap = max r.deq.cap (r.deq.len+r.a.toNat) := by
  obtain ⟨run,valid,_⟩ := c.reserve r
  have yes : (Reserve.Operation.exact.result r).ok := ok
  rw [if_pos yes] at run
  exact ⟨run,valid.valid,valid.items,Reserve.exact_cap ok⟩

theorem ReserveCertificate.refusal (c : ReserveCertificate s root q) (r : Request) (bad : (q.result r).ok = false) :
    let m := (q.result r).mem
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some r.deq.owner) none) m ∧ m.held = r.mem.held := by
  obtain ⟨run,valid,_⟩ := c.reserve r
  obtain ⟨owner,held⟩ := valid.refusal bad
  exact ⟨by simpa [owner,bad] using run,held⟩

theorem ReserveCertificate.preflight (c : ReserveCertificate s root q) (r : Request)
    (large : 2^63 < r.deq.len+r.a.toNat) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some r.deq.owner) none) r.mem := by
  obtain ⟨run,_,_⟩ := c.reserve r
  rw [Reserve.Operation.result,Reserve.overflow _ _ large] at run
  exact run

end ViveProofs.Libraries.WordDeque
