-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Grants
import Vive.Std.Runtime

/-! Build the initial local, shared and proof state for the supplied grants. -/

namespace Vive.Runtime.Service

open Standard (Local Shared)

def Grants.initial (a : Grants) (id : Nat) : Local :=
  ((System.initial a.slots, {owned := a.ends}),
    granted a.publication {}, granted a.transaction (some id))

def Grants.shared (a : Grants) : Shared 3 :=
  (((), {ends := a.ends}), Publish.Raw.empty 3, {})

def Grants.territory (a : Grants) : Standard.Territory :=
  ((List.range a.slots, .both), granted a.publication (), granted a.transaction true)

end Vive.Runtime.Service
