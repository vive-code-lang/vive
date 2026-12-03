-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordSet.Declaration
import Vive.Core.Reference.Library.WordSet.Write.Reader

/-! Both growth paths preserve all prior residents in order.
    Insertion adds a key only on a miss, reserving growth for
    a full backing. A denied request retains the input owner. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core Reference Library.WordSet
variable {s : Supplied.Snapshot}

def writeContract (b : Bool) : Contract where
  parameters := [(.edit,collection.resource),(.value,named (if b then "Key" else "Count"))]
  result := .result (named (if b then "Inserted" else "Done")) (named "Refused")
def writeName (b : Bool) := if b then "insert" else "reserve"
abbrev WriteCertificate (s : Supplied.Snapshot) (root : String) (b : Bool) :=
  Bound s root (writeContract b) domains (fun p q => Write.Certificate p q b)
def inspectWrite (t : Supplied.Translation s root) (b : Bool) : Result (WriteCertificate s root b) :=
  bindContract t (collection.qualified (writeName b)) (writeContract b) domains (fun p q => Write.certify? p q b)
def certifyWrite (s : Supplied.Snapshot) (root : String) (b : Bool) := Supplied.certify s root >>= fun t => inspectWrite t b

theorem WriteCertificate.result (c : WriteCertificate s root b) (r : Request) :
    let o := Write.outcome b r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      (Write.out r o (Write.updates b r)) o.mem ∧
      o.t.Valid ∧ o.mem.held=r.mem.held+4*(o.t.cap-r.t.cap) := by
  have run := c.entry.resultAt (c.worker.worker.executes r)
  simp only [Write.spec,Write.form] at run
  exact ⟨run,Write.consistent (Write.chosen b r),Write.held (Write.path b r) r⟩

theorem WriteCertificate.reserve (c : WriteCertificate s root false) (r : Request) :
    let o := Write.outcome false r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      (Write.out r o false) o.mem ∧ o.t.items=r.t.items ∧ (o.ok → r.t.len+r.key.toNat≤o.t.cap) :=
  ⟨(c.result r).1,Write.reserves r⟩

theorem WriteCertificate.insert (c : WriteCertificate s root true) (r : Request) (ok : (Write.outcome true r).ok) :
    let o := Write.outcome true r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      #[some o.t.owner,Library.word r.key,Library.word 0,Library.word (if r.key∈r.t.items then 0 else 1)] o.mem ∧
      (∀ w, w∈o.t.items ↔ w=r.key ∨ w∈r.t.items) ∧ (r.key∉r.t.items → Added r.t.items o.t.items r.key) := by
  have run := (c.result r).1
  refine ⟨?_,Write.updated r ok,Write.inserted r ok⟩
  by_cases h : r.key∈r.t.items <;> simpa [Write.out,Write.updates,Write.flag,Request.has,Table.contains,h,ok] using run

theorem WriteCertificate.refused (c : WriteCertificate s root b) (r : Request) (deny : (Write.outcome b r).ok=false) :
    let m := (Write.outcome b r).mem
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      #[some r.t.owner,Library.word r.key,Library.word 1,Library.word 0] m ∧ m.held=r.mem.held := by
  obtain ⟨same,paid⟩ := Write.unchanged r deny
  have run := (c.result r).1
  simp [Write.out,Write.updates,Write.flag,deny,same] at run
  exact ⟨run,paid⟩

theorem WriteCertificate.duplicate (c : WriteCertificate s root true) (r : Request) (h : r.key∈r.t.items) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      #[some r.t.owner,Library.word r.key,Library.word 0,Library.word 0] r.mem := by
  have run := (c.result r).1
  simpa [Write.out,Write.updates,Write.flag,Write.duplicate r h,Request.has,Table.contains,h] using run

theorem WriteCertificate.reuse (c : WriteCertificate s root true) (r : Request) (h : r.t.len<r.t.cap) :
    let o := Write.outcome true r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Write.input r) r.mem true
      (Write.out r o (Write.updates true r)) r.mem ∧ o.ok ∧ o.t.cap=r.t.cap := by
  have run := (c.result r).1
  obtain ⟨yes,mem,cap⟩ := Write.available r (Write.room r h)
  rw [mem] at run
  exact ⟨run,yes,cap⟩

end ViveProofs.Libraries.WordSet
