-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.WordMap.Read

/-! S-LIBRARY-032 and S-LIBRARY-035. The map retains its nominal
    types, including the declared parameter modes and finalizer. The
    concrete selected queries refine lookup in the stored key/value pairs. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def named (ty : String) := Vive.Surface.Ty.named ("std.hashmap." ++ ty)

def domains (e : Entry s root) : Prop :=
  e.interval (named "Count") = some (0,2^64-1) ∧ e.interval (named "Key") = some (0,2^64-1) ∧
  e.interval (named "Value") = some (0,2^64-1) ∧ e.interval (named "Inserted") = some (0,1) ∧
  e.interval (named "Empty") = some (0,0) ∧ e.interval (named "Done") = some (0,0) ∧
  e.interval (named "Refused") = some (0,0) ∧
  (e.source.types.resources["std.hashmap.Map"]? = some (some "release") ∨
   e.source.types.resources["std.hashmap.Map"]? = some (some "std.hashmap.release"))

instance (e : Entry s root) : Decidable (domains e) := by unfold domains; infer_instance

def declaration (q : Query) : Contract where
  parameters :=
    let mode := if q.views then .view else if q = .release then .take else .edit
    [(mode,named "Map")] ++ if q.keyed then [(.value,named "Key")] else []
  result := match q with
    | .len | .capacity => .result (named "Count") (named "Refused")
    | .contains | .isEmpty => .result (.named "Bool") (named "Refused")
    | .get => .result (named "Value") (named "Empty")
    | .release => .result (named "Done") (named "Done")

structure Certificate (s : Supplied.Snapshot) (root : String) (q : Query) where
  entry : Entry s root
  nominal : domains entry
  public_ : (declaration q).matches entry
  worker : Read entry.graph entry.proc q

def inspect (t : Supplied.Translation s root) (q : Query) : Result (Certificate s root q) := do
  let e ← Entry.ofSelection t
  if h : domains e ∧ (declaration q).matches e then
    let some w := Inspect.certify? e.graph e.proc q | throw s!"'{root}' does not implement {q.name}"
    return ⟨e,h.1,h.2,w⟩
  else throw s!"'{root}' has a different declaration from std.hashmap.{q.name}"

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
