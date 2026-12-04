-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ambient.Service
import Vive.Core.Native.ViewC.Foreign.Contract
import Vive.Core.Native.FloatingC.Hosted.Catalog
import Vive.Core.Reference.Ambient.Service

/-! The two kinds of synchronous calls share one changing host
    state. Numerical calls execute the declared ambient arithmetic.
    External calls receive values and byte descriptors and may
    edit only their permitted mutable ranges. -/
namespace Vive.Core.Native.ViewC.Ambient
open Reference
open FloatingC.Ambient (Leaf)
open ViewC.Foreign (Catalog)

def declared (p : Checked) (q : CheckedProc) :=
  match q.decl.nativeLeaf with
  | some (.ambient _) => FloatingC.Hosted.Declared p q.decl
  | _ => True

instance : Decidable (declared p q) := by unfold declared; split <;> infer_instance

abbrev Covered (src : Checked) := Foreign.Covers (Foreign.catalog src) src ∧ ∀ q ∈ src.procs, declared src q

def serve (registry : Catalog) (env : C.Views.Ambient.Services σ) : Provider.Oracle σ := fun leaf =>
  match leaf with
  | .external _ => Foreign.oracle registry env.external leaf
  | _ => Reference.Ambient.serve env.numeric leaf

end Vive.Core.Native.ViewC.Ambient
