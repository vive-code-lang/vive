-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Drain.Reader

/-! S-LIBRARY-030. An owning drain retains words outside the
    selected interval, narrowing its unread portion from either
    direction. Finishing and discarding settle the same backing. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def drainContract (q : Drain.Operation) : Contract where
  parameters := match q with
    | .create => [(.take,collection.resource),(.value,named "Count"),(.value,named "Count")]
    | .len => [(.view,named "Drain")] | .next _ => [(.edit,named "Drain")]
    | .finishEmpty | .release => [(.take,named "Drain")]
  result := match q with
    | .create => .result (named "Drain") collection.resource
    | .len => .result (named "Count") (named "Refused")
    | .next _ => .result (named "Value") (named "Empty")
    | .finishEmpty => .result collection.resource (named "Drain")
    | .release => .result (named "Done") (named "Done")

abbrev DrainCertificate (s : Supplied.Snapshot) (root : String) (q : Drain.Operation) :=
  Bound s root (drainContract q) (finalized drainOwner) (fun p proc => Drain.Certificate p proc q)

def inspectDrain (t : Supplied.Translation s root) (q : Drain.Operation) : Result (DrainCertificate s root q) :=
  bindContract t q.name (drainContract q) (finalized drainOwner) (fun p proc => Drain.certify? p proc q)

def certifyDrain (s : Supplied.Snapshot) (root : String) (q : Drain.Operation) :
    Result (DrainCertificate s root q) := do inspectDrain (← Supplied.certify s root) q


theorem DrainCertificate.executes (c : DrainCertificate s root q) (x : q.Input) :
    let f := q.spec x
    ResultAt c.entry f.policy (c.worker.worker.cost.bound f.units) f.args f.initial f.ok f.out f.final :=
  c.entry.resultAt (c.worker.worker.executes x)

theorem DrainCertificate.acquires (c : DrainCertificate s root .create) (r : Request) (h : Drain.permits r) :
    let d := Drain.created r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (Drain.startInput r) r.mem true
      #[none,Library.word r.a,Library.word r.b,Drain.choice true d.owner] r.mem ∧
    d.Valid ∧ d.unread = Drain.interval r ∧ d.image.storage = r.deq.image.storage :=
  ⟨by simpa [Drain.Operation.spec,Drain.start,Drain.startOut,h,Library.Adapter.Cost.bound] using c.executes r,
    Drain.valid h,rfl,Drain.Cursor.open_storage r.deq h⟩

theorem DrainCertificate.invalid (c : DrainCertificate s root .create) (r : Request) (h : ¬Drain.permits r) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (Drain.startInput r) r.mem true
      #[none,Library.word r.a,Library.word r.b,Drain.choice false r.deq.owner] r.mem := by
  simpa [Drain.Operation.spec,Drain.start,Drain.startOut,h,Library.Adapter.Cost.bound] using c.executes r

theorem DrainCertificate.length (c : DrainCertificate s root .len) (r : Drain.Context) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed #[some (Drain.view r.d),none,none] r.mem true
      #[some (Drain.view r.d),Library.word 0,Library.word r.d.remaining.length.toUInt64] r.mem := by
  rw [r.valid.remainder]; exact c.executes r

theorem DrainCertificate.next (c : DrainCertificate s root (.next side)) (r : Drain.Context) (h : r.d.active) :
    let d := r.d.next side
    let x := r.d.wordAt side
    ResultAt c.entry r.policy c.worker.worker.cost.fixed #[some r.d.owner,none,none] r.mem true
      #[some d.owner,Library.word 0,Library.word x] r.mem ∧ d.Valid ∧ d.survivors = r.d.survivors ∧
    r.d.remaining = (if side = .front then x :: d.remaining else d.remaining ++ [x]) := by
  refine ⟨?_,r.valid.next side,rfl,?_⟩
  · simpa [Drain.Operation.spec,Drain.advance,Library.Adapter.Cost.bound,r.valid.read h] using c.executes r
  · cases side
    · exact r.valid.front h
    · exact r.valid.back h

theorem DrainCertificate.exhausted (c : DrainCertificate s root (.next side)) (r : Drain.Context) (h : ¬r.d.active) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed #[some r.d.owner,none,none] r.mem true
      #[some r.d.owner,Library.word 1,Library.word 0] r.mem := by
  obtain ⟨_,empty,same⟩ := r.valid.exhausted h side
  simpa [Drain.Operation.spec,Drain.advance,Library.Adapter.Cost.bound,empty,same] using c.executes r

theorem DrainCertificate.pending (c : DrainCertificate s root .finishEmpty) (r : Drain.Context) (h : r.d.active) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed #[some r.d.owner,none] r.mem true
      #[none,Drain.choice false r.d.owner] r.mem := by
  simpa [Drain.Operation.spec,Drain.finish,Drain.closeResult,Drain.Cursor.cost,Library.Adapter.Cost.bound,h] using c.executes r

theorem DrainCertificate.finished (c : DrainCertificate s root .finishEmpty) (r : Drain.Context) (h : ¬r.d.active) :
    let v := r.d.finish
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.d.cost) #[some r.d.owner,none] r.mem true
      #[none,Drain.choice true v.owner] r.mem ∧ v.Valid ∧
    v.items = r.d.v.items.take r.d.selected.first ++ r.d.v.items.drop r.d.selected.stop ∧ v.cap = r.d.v.cap :=
  ⟨by simpa [Drain.Operation.spec,Drain.finish,Drain.closeResult,h] using c.executes r,r.valid.result⟩

theorem DrainCertificate.released (c : DrainCertificate s root .release) (r : Drain.Context) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Drain.releaseCost r.d)) #[some r.d.owner,none,none] r.mem true
      #[none,Library.word 0,Library.word 0] {r.mem with held := r.mem.held-r.d.v.cap} := c.executes r

end ViveProofs.Libraries.WordDeque
