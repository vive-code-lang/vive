-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectPlan
import Vive.HostView.ABI

namespace Vive.Core.Native

/-- The caller determines which worker preconditions hold throughout a unit. -/
inductive CallBoundary where
  | bare
  | host
  | worker (strict : Bool)

def CallBoundary.admitsByteLoans (boundary : CallBoundary) := !(boundary matches .bare)

def CallBoundary.context (boundary : CallBoundary)
    (imported : String → Nat → CallSummary := fun _ => CallSummary.unknown)
    (abi : HostView.ABI := .direct none) : EffectContext :=
  { hostEntry := boundary matches .host, lookup := imported, isCallback := abi.isCallback,
    admittedFields := if abi matches .callbacks then false else boundary.admitsByteLoans }

end Vive.Core.Native
