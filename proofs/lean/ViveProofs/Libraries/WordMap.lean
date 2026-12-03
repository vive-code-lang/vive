-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Init
import ViveProofs.Libraries.WordMap.Clear
import ViveProofs.Libraries.WordMap.Size
import ViveProofs.Libraries.WordMap.Write
import ViveProofs.Libraries.WordMap.Remove
import ViveProofs.Libraries.WordMap.Iteration
import Vive.Core.Reference.Library.WordMap.Read

/-! S-LIBRARY-032 and S-LIBRARY-035. The map retains its nominal
    types, including the declared parameter modes and finalizer. The
    concrete selected queries refine lookup in the stored key/value pairs. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def declaration (q : Query) : Contract where
  parameters :=
    let mode := if q.views then .view else if q = .release then .take else .edit
    [(mode,named "Map")] ++ if q.keyed then [(.value,named "Key")] else []
  result := match q with
    | .len | .capacity => .result (named "Count") (named "Refused")
    | .contains | .isEmpty => .result (.named "Bool") (named "Refused")
    | .get => .result (named "Value") (named "Empty")
    | .release => .result (named "Done") (named "Done")

abbrev Certificate (s : Supplied.Snapshot) (root : String) (q : Query) :=
  Implementation s root (declaration q) (fun p proc => Read p proc q)

def inspect (t : Supplied.Translation s root) (q : Query) : Result (Certificate s root q) :=
  implement t q.name (declaration q) fun p proc => Inspect.certify? p proc q

def certify (s : Supplied.Snapshot) (root : String) (q : Query) : Result (Certificate s root q) := do
  inspect (← Supplied.certify s root) q

/-- The query terminates with exactly the public tag, payload and owner
    slots in `Query.result`. Lookup agrees with the unique stored pair,
    including when its value is zero. The result holds for both the
    expanded source and the selected serial Reference runner. -/
theorem Certificate.read (c : Certificate s root q) (t : Table) (v : t.Valid) (k : UInt64) :
    ResultAt c.entry policy (c.worker.cost.bound (t.depth k)) (q.args t k) m true
      (q.result t k) (q.final t m) ∧
    (∀ value, t.get k = some value ↔ ∃ i, t.at? i = some ⟨k,value⟩) :=
  ⟨c.entry.resultAt (c.worker.executes t v k policy m),fun _ => v.unique.lookup⟩

end ViveProofs.Libraries.WordMap
