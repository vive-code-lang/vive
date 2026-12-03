-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Contract

/-! Nominal declarations shared by the word-vector and word-deque
    interfaces. The module qualification remains part of each type. -/
namespace ViveProofs.Libraries
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}
open Vive.Core (Checked CheckedProc Result)
open Vive.Surface (Ty)

structure Collection where
  moduleName : String
  owner : String

namespace Collection

def qualified (n : Collection) (ty : String) := n.moduleName ++ "." ++ ty
def named (n : Collection) (ty : String) := Ty.named (n.qualified ty)
def resource (n : Collection) := n.named n.owner

def domains (n : Collection) (e : Entry s root) : Prop :=
  e.interval (n.named "Count") = some (0,2^64-1) ∧ e.interval (n.named "Value") = some (0,2^64-1) ∧
  e.interval (n.named "Empty") = some (0,0) ∧ e.interval (n.named "Done") = some (0,0) ∧
  e.interval (n.named "Refused") = some (0,0) ∧
  (e.source.types.resources[n.qualified n.owner]? = some (some "release") ∨
   e.source.types.resources[n.qualified n.owner]? = some (some (n.qualified "release")))

instance (n : Collection) (e : Entry s root) : Decidable (n.domains e) := by unfold domains; infer_instance

abbrev Implementation (n : Collection) (s : Supplied.Snapshot o) (root : String) (spec : Contract)
    (proof : Checked → CheckedProc → Type) := Bound s root spec n.domains proof

def inspect (n : Collection) (t : Supplied.Translation s root) (name : String) (spec : Contract)
    {proof : Checked → CheckedProc → Type} (check : (p : Checked) → (q : CheckedProc) → Option (proof p q)) :
    Result (n.Implementation s root spec proof) :=
  bindContract t (n.qualified name) spec n.domains check

end Collection
end ViveProofs.Libraries
