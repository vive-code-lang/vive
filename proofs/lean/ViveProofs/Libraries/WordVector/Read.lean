-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Read.Reader

/-! S-LIBRARY-023 through S-LIBRARY-027. The concrete read providers
    and the ordinary Surface search retain the immutable vector. -/
namespace ViveProofs.Libraries.WordVector
variable {s : Supplied.Snapshot}
open Vive.Core Reference Library.WordVector

def readContract (q : Read.Query) : Contract where
  parameters := [(.view,collection.resource)] ++
    if q.keyed then [(.value,named (if q = .get then "Count" else "Value"))] else []
  result := match q with
    | .find => named "Search"
    | .len | .capacity => .result (named "Count") (named "Refused")
    | .get => .result (named "Value") (named "Empty")
    | .contains | .isEmpty => .result (.named "Bool") (named "Refused")

def searchLayout (e : Entry s root) := e.source.types.alternatives (named "Search") =
  #[("Found",#[named "Count"]),("Missing",#[]),("ReadRefused",#[])]

instance (e : Entry s root) : Decidable (searchLayout e) := by unfold searchLayout; infer_instance

structure ReadCertificate (s : Supplied.Snapshot) (root : String) (q : Read.Query)
    extends collection.Implementation s root (readContract q) (fun p proc => Read.Certificate p proc q) where
  layout : q = .find → searchLayout entry

def inspectRead (t : Supplied.Translation s root) (q : Read.Query) : Result (ReadCertificate s root q) := do
  let impl ← collection.inspect t q.name (readContract q) fun p proc => Read.certify? p proc q
  if h : q = .find → searchLayout impl.entry then return ⟨impl,h⟩
  throw s!"'{root}' has different search alternatives from std.vector.find"

def certifyRead (s : Supplied.Snapshot) (root : String) (q : Read.Query) : Result (ReadCertificate s root q) := do
  inspectRead (← Supplied.certify s root) q

/-- The public query terminates with the exact tagged payload, the
    original vector and any scalar argument. All memory is preserved. -/
theorem ReadCertificate.read (c : ReadCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (r.vec.position r.a))
      (q.args r) r.mem true (q.output r) r.mem :=
  c.entry.resultAt (c.worker.read r)

/-- The first match is the only index that can be returned. The
    Search.ReadRefused alternative is unreachable for valid buffers. -/
theorem ReadCertificate.find (c : ReadCertificate s root .find) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (r.vec.position r.a))
      (Read.Query.find.args r) r.mem true (Read.Query.find.output r) r.mem ∧
    (r.vec.found r.a ↔ r.a ∈ r.vec.items) ∧
    (r.vec.found r.a → r.vec.items[r.vec.position r.a]? = some r.a ∧
      ∀ i < r.vec.position r.a, r.vec.items[i]? ≠ some r.a) :=
  ⟨c.read r,r.vec.contains _,r.vec.first _⟩

end ViveProofs.Libraries.WordVector
