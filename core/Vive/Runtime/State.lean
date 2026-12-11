-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Grants
import Vive.Std.Runtime

/-! Build the initial local, shared and proof state, and interpret launch options. -/

namespace Vive.Runtime.Service

open Standard (Local Shared)

/-- The scheduler and protocol histories use the same closed-service
    inputs, including publication index 1 and the configured reply. -/
@[inline] def RunOptions.event (cfg : RunOptions) : Standard.Event :=
  ((cfg.allocation,cfg.channelIO),1,⟨some ⟨cfg.deliver,cfg.ack⟩,cfg.cancel⟩)

def Grants.initial (a : Grants) (id : Nat) : Local :=
  ((System.initial a.slots, {owned := a.ends}),
    granted a.publication {}, granted a.transaction (some id))

def Grants.shared (a : Grants) : Shared 3 :=
  (((), {ends := a.ends}), Publish.Raw.empty 3, {})

def Grants.territory (a : Grants) : Standard.Territory :=
  ((List.range a.slots, .both), granted a.publication (), granted a.transaction true)

end Vive.Runtime.Service
