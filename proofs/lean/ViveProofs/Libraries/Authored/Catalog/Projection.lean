-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Adapter.Projection

/-! The Surface result tag determines the raw Core exit. A
    projection chooses its payload slots and omits consumed
    inputs before checking the raw selected procedure. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference Reference.Library Adapter
export Raw (scalar packed borrow)

def fromFamily [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Family spec K W V p) : Rule :=
  .ofCounted (Raw.fromFamily text layout spec cfg)

def project [DecidableEq W] [DecidableEq V] (text : Meaning) (layout : Layout)
    (spec : I → Call) (cfg : (p : Checked) → Cases spec K W V p) : Rule :=
  .ofCounted (Raw.project text layout spec cfg)
end Catalog

end ViveProofs.Libraries.Authored
