-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Registry
import Vive.Core.Native.Resources.Source

/-! Pair a source storage shape with the corresponding destructor
under the selected object allocator profile. -/
namespace Vive.Core.Native.Resources.Aligned

open Vive.C.Resources (Registry)
open Vive.C.Resources.Aligned (Profile select)

structure Checked (p : Profile) (r : Registry) (rs : List Record) (layout : Layout) (ty : Ty) where
  plan : Resources.Checked (select r p) rs layout ty
  element : p.fits plan.shape

def check (p : Profile) (r : Registry) (rs : List Record) (layout : Layout) : (ty : Ty) → Option (Checked p r rs layout ty) :=
  let projected := select r p
  fun ty => do
    let c ← Resources.check projected rs layout ty
    if h : p.fits c.shape then some ⟨c,h⟩ else none

end Vive.Core.Native.Resources.Aligned
