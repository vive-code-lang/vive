-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Actions
import Vive.Core.Reference.Library.WordDeque.Contiguous.Tests

/-! Check every selected placement path through the supplied caller
    and its exact worker. Metrics, guards, moves and the final owner
    all refer to the original sequence. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

open Adapter
private def reader (s : Route) (p : Checked) : Reader (env (α:=α) (s:=s)) p where
  compare := compare s
  calculate := calculate s
  primitive op f m := movement s op f m <|> metrics.effect? op f m <|> structured? values op f m

def paths (p : Checked) : Cases (spec (α:=α)) Route Mark (Payload Mark State) p where
  all := Route.all
  covers := Route.covers
  classify := fun r => classify r.deq
  world _ := env
  pattern := pattern
  meaning := meaning
  reader s := reader s p

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  ScalarCall.certify? (paths p) proc false .zero

end Contiguous

end Vive.Core.Reference.Library.WordDeque
