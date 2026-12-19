-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Symbol

/-! Each renamer derivation supplies the symbolic binding on a graph edge. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
private theorem disabled {path : Routes cfg} (h : ∀ e, path.enters pc e → False) : Names path pc i key :=
  .common (fun _ => key) (fun e arc => (h e arc).elim) (fun _ _ => .inr rfl)

theorem expand {path : Routes cfg} (src : Named cfg pc i key) : Names path pc i key := by
  refine Named.rec (motive_1:=fun pc i k _ => Names path pc i k) (motive_2:=fun e i k _ => Sends path e i k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ src
  · exact fun h => .fixed h
  · exact .current
  · intro pc i miss
    apply disabled
    intro e arc
    have mem := path.listed arc
    rw [miss] at mem; contradiction
  · intro pc i v take _ _ ih
    refine .common (fun e => if take e then v else .param pc i)
      (fun e arc => ih e (path.listed arc)) (by intro e _; dsimp only; split <;> simp)
  · exact .entry
  · exact fun hit => .store hit
  · exact fun hit _ ih => .copy (found hit) ih
  · exact fun miss _ ih => .keep (fun _ => skipped miss) ih

theorem expand_input {path : Routes cfg} (src : Incoming cfg e i key) : Sends path e i key := by
  cases src with
  | entry => exact .entry
  | write hit => exact .store hit
  | copied hit earlier => exact .copy (found hit) (expand earlier)
  | kept miss earlier => exact .keep (fun _ => skipped miss) (expand earlier)

end ViveProofs.Optimization.Naming.Dynamic
