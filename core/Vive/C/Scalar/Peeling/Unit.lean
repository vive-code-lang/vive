-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Profiles.Unit
import Vive.C.Scalar.Peeling.Worker

namespace Vive.C.Scalar.Peeling

abbrev strategy : Profiles.Strategy := ⟨Pair,plain,fun h c _ => validate h c,Pair.named⟩
abbrev family (_ : List String) := strategy
abbrev Workers := Profiles.Workers strategy
abbrev Units := Profiles.Units strategy
abbrev compare := Profiles.compare strategy

end Vive.C.Scalar.Peeling
