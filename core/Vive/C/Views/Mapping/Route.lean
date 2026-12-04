-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Copy.Route
import Vive.C.Views.Mapping.Syntax

/-! Count the residual labels for the two layouts and recover the
    associated scratch, bound and publication. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)
open Counted (operand constant bump)

def Plan.base (p : Plan) : Copy.Plan := let g := p.guard_
  ⟨g.minimum.toUInt64,g.size,g.read,g.written,g.source,g.target,p.exit,p.fallback⟩

inductive Limit where
  | noRow | omitted | checked (size : UInt64)
  deriving DecidableEq, Repr

def Limit.steps : Limit → Nat | .noRow => 0 | _ => 1
def Limit.bound : Limit → Option UInt64 | .checked b => some b | _ => none

structure Route where
  spec : Copy.Route
  limit : Limit
  deriving Repr, DecidableEq

abbrev Route.label (r : Route) := r.spec.label
abbrev Route.temp (r : Route) := r.spec.scratch.element
abbrev Route.sample (r : Route) := r.spec.scratch.sample

def Plan.extra (p : Plan) := if p.binding.captured.isSome then 1 else 0
def readLane (i : Nat) := 2 + 4*i
def Plan.call (p : Plan) := readLane p.source.bytes + p.extra
def Route.writeLane (r : Route) (p : Plan) (i : Nat) := p.call + 1 + r.limit.steps + 4*i

private def getLimit (p : Plan) : Option Block → Limit
  | some (.branch ..) => .checked p.target.maxValue
  | some (.jump _) => .omitted
  | _ => .noRow

def propose (p : Plan) (w : Worker) : Option Route := do
  let first ← (p.fallback.drop 1).toNat?
  let .call site ← w.fetch (C.label (first+p.call)) | none
  let .assign result _ _ ← w.fetch p.exit | none
  let scratch ← Copy.scratch? p.base w
  let r : Copy.Route := ⟨first,scratch,site,result⟩
  return ⟨r,getLimit p (w.fetch (r.label (p.call+1)))⟩

end Vive.C.Views.Mapping
