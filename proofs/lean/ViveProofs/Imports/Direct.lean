-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Imports.Catalog
import ViveProofs.HashMaps

namespace ViveProofs.Imports
open Vive.Surface.Frame (Codes)

theorem overlay (base added : Codes) (name : String) :
    (base.includeDirect added).direct[name]? = (added.direct[name]? <|> base.direct[name]?) :=
  HashMaps.lookup_insertMany base.direct added.direct name

end ViveProofs.Imports
