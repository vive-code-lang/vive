-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Capacity.Reader
import Vive.Core.Reference.Library.WordVector.Capacity.Init

/-! S-LIBRARY-023. Initialization, reserve and shrink act on the selected
    allocation policy. Changes of backing preserve every live element. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def initContract : Contract := ⟨[(.value,named "Count")],.result collection.resource (named "Refused")⟩
abbrev InitCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root initContract Capacity.Init.Certificate

def inspectInit (t : Supplied.Translation s root) : Result (InitCertificate s root) :=
  collection.inspect t "init" initContract Capacity.Init.certify?

def certifyInit (s : Supplied.Snapshot) (root := "init") : Result (InitCertificate s root) := do
  inspectInit (← Supplied.certify s root)

theorem InitCertificate.init (c : InitCertificate s root) (r : Capacity.Init.Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true r.output r.acquired.2 ∧
      r.fresh.Valid ∧ r.fresh.len = 0 ∧ r.fresh.cap = r.cap.toNat :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),r.valid,rfl,rfl⟩

def capacityContract (q : Capacity.Operation) : Contract where
  parameters := [(.edit,collection.resource)] ++ if q.arity = .zero then [] else [(.value,named "Count")]
  result := .result (named "Done") (named "Refused")

abbrev CapacityCertificate (s : Supplied.Snapshot) (root : String) (q : Capacity.Operation) :=
  collection.Implementation s root (capacityContract q) (fun p proc => Capacity.Certificate p proc q)

def inspectCapacity (t : Supplied.Translation s root) (q : Capacity.Operation) : Result (CapacityCertificate s root q) :=
  collection.inspect t q.name (capacityContract q) (fun p proc => Capacity.certify? p proc q)

def certifyCapacity (s : Supplied.Snapshot) (root : String) (q : Capacity.Operation) :
    Result (CapacityCertificate s root q) := do inspectCapacity (← Supplied.certify s root) q

theorem CapacityCertificate.capacity (c : CapacityCertificate s root q) (r : Request) :
    let o := q.result r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args q.arity) r.mem true
      (r.output q.arity (some o.vec) o.ok 0) o.mem ∧ Capacity.Preserves r o :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),q.preserves r⟩

theorem CapacityCertificate.refusal (c : CapacityCertificate s root q) (r : Request) (no : (q.result r).ok = false) :
    let m := (q.result r).mem
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args q.arity) r.mem true
      (r.output q.arity (some r.vec) false 0) m ∧ m.held = r.mem.held := by
  obtain ⟨run,keep⟩ := c.capacity r
  obtain ⟨same,held⟩ := keep.refusal no
  exact ⟨by rwa [no,same] at run,held⟩

theorem CapacityCertificate.overflow (c : CapacityCertificate s root q) (r : Request)
    (grow : q = .reserve ∨ q = .reserveExact) (large : 2^64 ≤ r.vec.len + r.a.toNat) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args .one) r.mem true
      (r.output .one (some r.vec) false 0) r.mem := by
  have small : ¬ Capacity.required r < 2^64 := Nat.not_lt.mpr large
  obtain ⟨run,_⟩ := c.capacity r
  rcases grow with rfl | rfl <;>
    simpa [Capacity.Operation.arity,Capacity.Operation.result,Capacity.Operation.route,
      Capacity.Operation.choose,Capacity.Operation.tests,Capacity.Route.run,Capacity.stay,small] using run

end ViveProofs.Libraries.WordVector
