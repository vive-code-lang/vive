-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Remove.Read

/-! S-LIBRARY-033 and S-LIBRARY-043. Both pair-returning forms have the
    same public effect. Their transport certificates distinguish the
    query passed by value from a loan of a fresh query snapshot. -/
namespace ViveProofs.Libraries.WordMap
variable {s : Supplied.Snapshot}
open Vive.Core Reference Library.WordMap

def removeContract (q : Remove.Operation) : Contract where
  parameters := [(.edit,named "Map"),(.value,named "Key")]
  result := if q.pair then named "Removal" else .result (named "Value") (named "Empty")

def removalLayout (e : Entry s root) := e.source.types.alternatives (named "Removal") =
  #[("Ok",#[named "Key",named "Value"]),("Err",#[named "Empty"])]

instance (e : Entry s root) : Decidable (removalLayout e) := by unfold removalLayout; infer_instance

structure RemoveCertificate (s : Supplied.Snapshot) (root : String) (q : Remove.Operation)
    extends Implementation s root (removeContract q) (fun p proc => Remove.Certificate p proc q) where
  layout : q.pair → removalLayout entry

def inspectRemove (t : Supplied.Translation s root) (q : Remove.Operation) : Result (RemoveCertificate s root q) := do
  let impl ← implement t q.name (removeContract q) (fun p proc => Remove.certify? p proc q)
  if h : q.pair → removalLayout impl.entry then return ⟨impl,h⟩
  throw s!"'{root}' has different removal alternatives from std.hashmap.{q.name}"

def certifyRemove (s : Supplied.Snapshot) (root : String) (q : Remove.Operation) : Result (RemoveCertificate s root q) := do
  inspectRemove (← Supplied.certify s root) q

/-- The tag distinguishes a miss from a hit with stored value zero.
    The key and map remain live on both outcomes. Only the queried pair
    is removed. Every other lookup, usable capacity and memory survive. -/
theorem RemoveCertificate.remove (c : RemoveCertificate s root q) (t : Table) (v : t.Valid) (k : UInt64) :
    ResultAt c.entry policy (c.worker.public_.cost.bound t.width) (Remove.args q t k) m true (Remove.output q t k) m ∧
      Remove.Guarantee t k := by
  obtain ⟨run,done⟩ := c.worker.removes v k
  exact ⟨c.entry.resultAt run,done⟩

/-- The two public procedures return the same surviving map, query,
    tag and ordered key/value payload. Binding.Certificate.passes and
    Binding.releaseTemps describe the intermediate handoff and cleanup. -/
theorem RemoveCertificate.pair (borrowed : RemoveCertificate s first .removeEntry)
    (direct : RemoveCertificate s second .takeEntry) (t : Table) (v : t.Valid) (k : UInt64) :
    let args := Remove.args .removeEntry t k
    let output := Remove.output .removeEntry t k
    ResultAt borrowed.entry policy (borrowed.worker.public_.cost.bound t.width) args m true output m ∧
      ResultAt direct.entry policy (direct.worker.public_.cost.bound t.width) args m true output m :=
  ⟨(borrowed.remove t v k).1,(direct.remove t v k).1⟩

end ViveProofs.Libraries.WordMap
