-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Surface.Intrinsic

/-- Recognize an integer without materializing its numeric bounds. -/
def integer? (name : String) : Option Core.IntRep :=
  if name == "word" then some Core.IntDomain.word.rep else Core.IntRep.ofName? name

end Vive.Surface.Intrinsic
