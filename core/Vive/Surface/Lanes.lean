-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Surface.Token

namespace Vive.Surface.Lanes

/-- Quotes select procedures. Only the intrinsic role denotes a packed operation. -/
@[inline] def parse? (t : Token) :=
  if t.isIntrinsic then Core.IR.LaneOp.parse? t.text else none

end Vive.Surface.Lanes
