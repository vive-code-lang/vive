-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Symbol

/-! Each renamer derivation supplies the symbolic binding on a graph edge. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
private theorem disabled {path : Routes cfg} (h : ∀ e, path.enters pc e → False) : Names path pc i key :=
  .common (fun _ => key) (fun e arc => (h e arc).elim) (fun _ _ => .inr rfl)

theorem single {path : Routes cfg} (one : cfg.predecessors[pc]! = [edge]) (sent : Sends path edge i key) :
    Names path pc i key := by
  refine .common (fun _ => key) ?_ (fun _ _ => .inr rfl)
  intro e et
  have mem := path.listed et
  rw [one] at mem
  rwa [List.mem_singleton.mp mem]

private theorem rows {path : Routes cfg} {rs : List (Edge × Value)} (order : rs.map Prod.fst = cfg.predecessors[pc]!.reverse)
    (sources : ∀ e w, (e,w) ∈ rs → Sends path e i w) (pick : (Value.param pc i).commonBy? Prod.snd rs = some key) :
    Names path pc i key := by
  classical
  let value := fun e => if h : path.enters pc e then (row_for order (path.listed h)).choose else .vacant
  have found (e) (h : path.enters pc e) : (e,value e) ∈ rs := by
    simp only [value,dif_pos h]
    exact (row_for order (path.listed h)).choose_spec
  exact .common value (fun e h => sources e _ (found e h)) (fun e h => common (norm:=Prod.snd) pick (found e h))

theorem expand {path : Routes cfg} (src : Named cfg pc i key) : Names path pc i key := by
  refine Named.rec (motive_1:=fun pc i k _ => Names path pc i k) (motive_2:=fun e i k _ => Sends path e i k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ src
  · exact fun h => .fixed h
  · exact .current
  · intro pc i miss
    apply disabled
    intro e arc
    have mem := path.listed arc
    rw [miss] at mem; contradiction
  · exact fun only_ _ ih => single only_ ih
  · exact fun rs order _ picked ih => rows order ih picked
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
