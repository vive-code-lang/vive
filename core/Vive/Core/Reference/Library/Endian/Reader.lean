-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Field
import Vive.Core.Reference.Library.Endian.Actions
import Vive.Core.Reference.Library.Endian.Guard

/-! Check the complete selected instruction path for every
    width and preflight outcome. The loop trip count comes
    from the checked field width. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private def paths (s : Format) (q : Operation) (p : Checked) : Cases (spec s q) Route Mark Unit p where
  all := Route.all
  covers := Route.covers
  classify := classify
  world := env s
  pattern := pattern q
  meaning := describes q s
  reader t := {trips := width t,compare := compare s t,calculate := calculate s t,primitive := primitive s t}

def certify? (p : Checked) (proc : CheckedProc) (s : Format) (q : Operation) : Option (Certificate p proc s q) :=
  if h : q.shape proc then ((paths s q p).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.Endian
