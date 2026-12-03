-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Profiles.Unit
import Vive.C.Scalar.Motion.Worker

namespace Vive.C.Scalar.Motion

abbrev strategy (offer : Providers) : Profiles.Strategy where
  Pair := fun h c => Pair h c offer
  plain := fun w => plain w offer
  validate := fun h c _ => validate h c offer
  named := Pair.named

abbrev Units (hs cs : List String) := Profiles.Units (strategy (providers hs)) hs cs
abbrev compare (hs cs : List String) := Profiles.compare (strategy (providers hs)) hs cs

end Vive.C.Scalar.Motion
