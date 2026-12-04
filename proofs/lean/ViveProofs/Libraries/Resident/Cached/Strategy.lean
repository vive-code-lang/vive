-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Worker

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Planner

open KeySort (Rows)

inductive Kind where
  | generic
  | word
  deriving DecidableEq

inductive Choice (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  | generic (g : Layout p q projection)
  | word (g : WordPlanner.Layout p q projection)

def Choice.kind : Choice p q projection → Kind
  | .generic _ => .generic
  | .word _ => .word

def read (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Choice p q projection) :=
  (inspect p q projection).map .generic <|> (WordPlanner.inspect p q projection).map .word

def Computed : Kind → Rows → RunPolicy → Memory → Option Plan → Memory → Prop
  | .generic => Plan.Calculation
  | .word => WordPlanner.Produced

theorem Computed.sorted (h : Computed k v pol m out after) : ∀ p, out = some p → Plan.Ready v p := by
  cases k with
  | generic => exact Plan.Calculation.sorted h
  | word => exact WordPlanner.Produced.sorted h

theorem Computed.storage (h : Computed k v pol m out after) :
    after.held = m.held + ((out.map (·.indices.size)).getD 0) := by
  cases k with
  | generic => exact Plan.Calculation.storage h
  | word => exact WordPlanner.Produced.storage h

theorem Choice.run {v : Rows} (g : Choice p q v.plan) (agrees : g.kind = k) :
    ∃ cost plan after, Returns p pol cost (Machine.frame q (args v none)) m plan.isSome (args v plan) after ∧
      Computed k v pol m plan after := by
  subst k
  cases g with
  | generic g => exact worker g
  | word g => exact WordPlanner.worker g

end Planner

end ViveProofs.Libraries.Resident.Cached
