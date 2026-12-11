-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.NumericProof

/-! Default endpoints and canonicality of a solved numeric requirement. -/
namespace ViveProofs.Packages.Contracts

open Vive.Surface

def minimum : Int := -(2^63)
def maximum : Int := 2^64-1
def startBound (q : NumericRequirements) := q.lowerAtMost.getD maximum
def endBound (q : NumericRequirements) := q.upperAtLeast.getD minimum

structure Canonical (q : NumericRequirements) : Prop where
  possible : q.possible
  normalized : q.Normalized
  start : startBound q ≤ maximum
  finish : minimum ≤ endBound q

end ViveProofs.Packages.Contracts
