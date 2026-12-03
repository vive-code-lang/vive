-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Contract
import Vive.Core.Reference.Library.WordMap.Model

/-! Public map contracts retain the exact nominal types, intervals, modes
    and the name of their finalizer. -/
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


structure Implementation (s : Supplied.Snapshot) (root : String) (spec : Contract)
    (proof : Checked → CheckedProc → Type) where
  entry : Entry s root
  nominal : domains entry
  public_ : spec.matches entry
  worker : proof entry.graph entry.proc

def implement (t : Supplied.Translation s root) (name : String) (spec : Contract)
    {proof : Checked → CheckedProc → Type} (check : (p : Checked) → (q : CheckedProc) → Option (proof p q)) :
    Result (Implementation s root spec proof) := do
  let e ← Entry.ofSelection t
  if h : domains e ∧ spec.matches e then
    let some w := check e.graph e.proc | throw s!"'{root}' does not implement std.hashmap.{name}"
    return ⟨e,h.1,h.2,w⟩
  else throw s!"'{root}' has a different declaration from std.hashmap.{name}"

end ViveProofs.Libraries.WordMap
