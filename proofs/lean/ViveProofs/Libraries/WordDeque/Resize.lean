-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Resize.Reader

/-! VC-007 and S-LIBRARY-041. Change the length of a circular sequence by
    removing or filling the affected suffix after preparation. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def resizeContract (q : Resize.Operation) : Contract where
  parameters := [(.edit,collection.resource)] ++ (if q = .clear then [] else [(.value,named "Count")]) ++
    (if q = .resize then [(.value,named "Value")] else [])
  result := .result (named "Done") (named "Refused")

abbrev ResizeCertificate (s : Supplied.Snapshot) (root : String) (q : Resize.Operation) :=
  collection.Implementation s root (resizeContract q) (fun p proc => Resize.Certificate p proc q)

def inspectResize (t : Supplied.Translation s root) (q : Resize.Operation) : Result (ResizeCertificate s root q) :=
  collection.inspect t q.name (resizeContract q) (fun p proc => Resize.certify? p proc q)

def certifyResize (s : Supplied.Snapshot) (root : String) (q : Resize.Operation) :
    Result (ResizeCertificate s root q) := do inspectResize (← Supplied.certify s root) q


theorem ResizeCertificate.executes (c : ResizeCertificate s root q) (r : Request) :
    let o := q.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.work r)) (r.args false q.arity) r.mem true
      (r.output q.arity (some o.deq.owner) (if o.ok then some 0 else none)) o.mem :=
  c.entry.resultAt (c.worker.worker.executes r)

theorem ResizeCertificate.truncates (c : ResizeCertificate s root .truncate) (r : Request) :
    let v := r.deq.retain r.a.toNat
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (r.deq.len-r.a.toNat)) (r.args false .one) r.mem true
      (r.output .one (some v.owner) (some 0)) r.mem ∧ v.Valid ∧ v.items = r.deq.items.take r.a.toNat :=
  ⟨c.executes r,r.valid.retain _,rfl⟩

theorem ResizeCertificate.clears (c : ResizeCertificate s root .clear) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.deq.len) (r.args false .zero) r.mem true
      (r.output .zero (some (Ring.empty r.deq.cap).owner) (some 0)) r.mem := c.executes r

theorem ResizeCertificate.resizes (c : ResizeCertificate s root .resize) (r : Request) (ok : (Resize.Operation.resize.result r).ok) :
    let o := Resize.Operation.resize.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Resize.Operation.resize.work r)) (r.args false .two) r.mem true
      (r.output .two (some o.deq.owner) (some 0)) o.mem ∧ o.deq.Valid ∧
      o.deq.items = r.deq.items.take r.a.toNat ++ List.replicate (r.a.toNat-r.deq.len) r.b ∧ o.deq.len = r.a.toNat :=
  ⟨by simpa [ok,Resize.Operation.arity] using c.executes r,Resize.success ok⟩

theorem ResizeCertificate.refusal (c : ResizeCertificate s root .resize) (r : Request)
    (no : (Resize.Operation.resize.result r).ok = false) :
    let m := (Resize.reserve r).mem
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .two) r.mem true
      (r.output .two (some r.deq.owner) none) m ∧ m.held = r.mem.held := by
  obtain ⟨long,deny,owner,mem,held⟩ := Resize.failure (r := r) no
  change (Resize.Operation.resize.result r).deq = r.deq at owner
  change (Resize.Operation.resize.result r).mem = (Resize.reserve r).mem at mem
  have work : Resize.Operation.resize.work r = 0 := by
    change Resize.excess r + (if (Resize.reserve r).ok then Resize.need r else 0) = 0
    simp [deny,Resize.excess,Nat.sub_eq_zero_of_le (Nat.le_of_lt long)]
  exact ⟨by simpa [Resize.Operation.arity,work,Library.Adapter.Cost.bound,no,owner,mem] using c.executes r,held⟩

end ViveProofs.Libraries.WordDeque
