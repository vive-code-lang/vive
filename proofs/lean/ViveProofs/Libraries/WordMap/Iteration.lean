-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Iteration.Read

/-! Owning word-map resource operations. The public facade creates and
    consumes drains and iterators. Internal steps yield the remaining
    pairs in physical order during disposal. -/
namespace ViveProofs.Libraries.WordMap
variable {s : Supplied.Snapshot}
open Vive.Core Reference Library.WordMap

private def carrier : Iteration.Kind → Vive.Surface.Ty
  | .drain => named "Drain" | .into => named "MapInto"

def iterationContract : Iteration.Operation → Contract
  | .enter k => ⟨[(.take,named "Map")],.result (carrier k) (named "Map")⟩
  | .count k => ⟨[(if k = .drain then .view else .edit,carrier k)],.result (named "Count") (named "Refused")⟩
  | .recover => ⟨[(.take,carrier .drain)],.result (named "Map") (carrier .drain)⟩
  | .release k => ⟨[(.take,carrier k)],.result (named "Done") (named "Done")⟩

def finalizer (e : Entry s root) (type name : String) :=
  let actual := e.source.types.resources["std.hashmap." ++ type]?
  actual = some (some name) ∨ actual = some (some ("std.hashmap." ++ name))

instance (e : Entry s root) (ty name : String) : Decidable (finalizer e ty name) := by
  unfold finalizer; infer_instance

structure IterationCertificate (s : Supplied.Snapshot) (root : String) (q : Iteration.Operation)
    extends Implementation s root (iterationContract q) (fun p proc => Iteration.Certificate p proc q) where
  iter : finalizer entry "MapInto" "release_into"
  drain : finalizer entry "Drain" "release_drain"

def inspectIteration (t : Supplied.Translation s root) (q : Iteration.Operation) : Result (IterationCertificate s root q) := do
  let impl ← implement t q.name (iterationContract q) (fun p proc => Iteration.certify? p proc q)
  if h : finalizer impl.entry "MapInto" "release_into" ∧ finalizer impl.entry "Drain" "release_drain" then
    return ⟨impl,h.1,h.2⟩
  throw s!"'{root}' has different finalizers from std.hashmap.{q.name}"

def certifyIteration (s : Supplied.Snapshot) (root : String) (q : Iteration.Operation) :
    Result (IterationCertificate s root q) := do
  inspectIteration (← Supplied.certify s root) q

open Iteration (Cursor)

/-- Exact variant, owner and memory for every public operation. In
    particular, both length queries preserve the whole cursor and
    report its remaining count. The release operations always dispose
    of the complete residual backing and return Ok(Done(0)). -/
theorem IterationCertificate.iterate (p : IterationCertificate s root q) (cur : Cursor) (v : cur.Ready) :
    ResultAt p.entry policy (p.worker.worker.cost.bound (q.units cur)) (q.args cur) m true
      (q.output cur) (q.final cur m) :=
  p.entry.resultAt (p.worker.call v)

/-- Both ownership transfers publish an iterator over the original
    storage at position zero. All allocator state is preserved. -/
theorem IterationCertificate.enter (p : IterationCertificate s root (.enter k)) (t : Table) (v : Layout t.width) :
    let cur := Cursor.fromMap t
    ResultAt p.entry policy p.worker.worker.cost.fixed #[some t.owner,none] m true
      #[none,some (Iteration.boxed true (cur.value k))] m ∧ cur.Ready := by
  have ready := Cursor.Ready.fresh v
  exact ⟨p.iterate _ ready,ready⟩

/-- An empty drain yields a valid map with the original capacity.
    A nonempty drain is returned intact in the error variant. -/
theorem IterationCertificate.recover (p : IterationCertificate s root .recover) (cur : Cursor) (v : cur.Ready) :
    ResultAt p.entry policy p.worker.worker.cost.fixed #[some (cur.value .drain),none] m true
      #[none,some (Iteration.recovery cur)] m ∧ (cur.len = 0 → cur.table.Valid) :=
  ⟨p.iterate _ v,v.recover⟩

end ViveProofs.Libraries.WordMap
