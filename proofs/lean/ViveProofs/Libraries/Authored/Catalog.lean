-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Basic

/-! Select an independent specification by authored procedure
    name and type tuple. The reader checks its implementation
    in the selected graph. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

def registry : Registry := Catalog.basic

end ViveProofs.Libraries.Authored
