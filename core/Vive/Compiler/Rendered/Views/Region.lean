-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Island
import Vive.Compiler.Rendered.Views.Arithmetic
import Vive.Compiler.Rendered.Views.Providers

/-!
# An exported byte worker group with arithmetic-region entries

The original active unit is retained. Removing each parsed helper
and its exact dispatch exposes the ordinary bodies for the ambient
group validator. Every selected member with a helper must match
both the stripped text and the checked source reduction.
-/

namespace Vive.Compiler.Rendered.Views.Region

open Core
open Native.ViewC.Region (All)

def strip (product : C.Export) (idx := C.Views.Region.index product.unit) :=
  {product with unit := C.Views.Region.fallback product.unit idx}

structure Artifact (req : Request) (src tgt : Checked) (root : String) (action : Result C.Export) where
  product : C.Export
  generated : action = .ok product
  ordinary : Providers.Artifact req src tgt root (.ok (strip product)) .ambient
  regions : All product.unit ordinary.chain.image.all

theorem Artifact.stripped (a : Artifact req src tgt root action) : strip a.product = a.ordinary.product :=
  Except.ok.inj a.ordinary.generated

theorem Artifact.unit (a : Artifact req src tgt root action) :
    C.Views.Region.fallback a.product.unit = a.ordinary.product.unit := congrArg C.Export.unit a.stripped

def read (req : Request) (src tgt : Checked) (root : String) (action : Result C.Export)
    (choices : List Optimization.Worker := []) : Result (Artifact req src tgt root action) :=
  match action with
  | .error why => .error why
  | .ok product => do
    let idx := C.Views.Region.index product.unit
    let body ← Providers.read req src tgt root (.ok (strip product idx)) choices .ambient
    let proof ← Native.ViewC.Region.check product.unit body.chain.image.all idx
    return ⟨product,rfl,body,proof.down⟩

end Vive.Compiler.Rendered.Views.Region
