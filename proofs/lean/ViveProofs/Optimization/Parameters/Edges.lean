-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Columns
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

abbrev Row := Edge × SSA.Value

end ViveProofs.Optimization.Parameters
