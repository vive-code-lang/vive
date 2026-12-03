-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Analysis

abbrev Links := Array (List Nat)

@[inline] def Links.neighbors (ps : Links) (i : Nat) := ps[i]?.getD []

end Vive.Analysis
