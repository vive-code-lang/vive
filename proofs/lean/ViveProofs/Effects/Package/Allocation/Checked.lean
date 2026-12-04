-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Positions
import ViveProofs.Surface.Layout.Contracts.Bounds

/-! Range checks over an output of declared width use exactly the
    structural predicate on its gathered logical words. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Layout (carrierCount)
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.Plan (Output)
open ViveProofs.Surface.Layout.Representation (CompleteSource)
open ViveProofs.Surface.Layout.Contracts (Checked checks_iff carrier_bounds)

theorem covered (c : CompleteSource e) (mem : r ∈ ranges e t 0 edge) : Covered r (carrierCount e t) := by
  have h := carrier_bounds c mem
  have valid : r.slot < carrierCount e t := by simpa using h.end_
  exact ⟨valid, fun g hit => Nat.lt_trans (h.guards.prior g hit) valid⟩

theorem placed_checked (c : CompleteSource e) (out : Output) (n : out.lanes.size = carrierCount e t) :
    ((ranges e t 0 edge).map out.place).all (·.accepts vals) ↔ Checked e (gather out vals) t 0 := by
  rw [placed_all,checks_iff c.certified]
  rw [n]
  exact fun _ mem => covered c mem

end ViveProofs.Effects.Package.Allocation
