-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Rail

/-! Each compressed renamer derivation expands to edge-by-edge bindings. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
private theorem disabled {path : Routes cfg} (h : ∀ e, path.enters pc e → False) : Names path pc i key :=
  .common (fun _ => key) (fun e arc => (h e arc).elim) (fun _ _ => .inr rfl)

private theorem bounded {path : Routes cfg} (run : pc < cfg.heads.size → Names path pc i key) : Names path pc i key := by
  by_cases bound : pc < cfg.heads.size
  · exact run bound
  exact disabled fun _ arc => bound (path.bound arc)

private theorem rows {path : Routes cfg} {rs : List (Edge × Value)} (order : rs.map Prod.fst = cfg.predecessors[pc]!.reverse)
    (sources : ∀ e w, (e,w) ∈ rs → Sends path e i w) (pick : (Value.param pc i).commonIncoming? (rs.map Prod.snd) = some key) :
    Names path pc i key := by
  classical
  let value := fun e => if h : path.enters pc e then (row_for order (path.listed h)).choose else .vacant
  have found (e) (h : path.enters pc e) : (e,value e) ∈ rs := by
    simp only [value,dif_pos h]
    exact (row_for order (path.listed h)).choose_spec
  exact .common value (fun e h => sources e _ (found e h)) (fun e h => common pick (List.mem_map_of_mem (f:=Prod.snd) (found e h)))

theorem expand {path : Routes cfg} (layout : Layout cfg) (src : Named cfg pc i key) : Names path pc i key := by
  refine Named.rec (motive_1:=fun pc i k _ => Names path pc i k) (motive_2:=fun e i k _ => Sends path e i k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ src
  · exact fun h => .fixed h
  · exact .current
  · intro pc i miss
    apply disabled
    intro e arc
    have mem := path.listed arc
    rw [miss] at mem; contradiction
  · intro pc i k v hit
    apply bounded
    intro inside
    have origin := layout.hit inside hit
    exact located_send origin (.store ⟨origin.1,.inr ⟨_,inside,hit⟩⟩)
  · intro pc i k j v hit _ sooner
    apply bounded
    intro inside
    have origin := layout.hit inside hit
    exact located_send origin (.copy origin.1 sooner)
  · intro pc i v _ miss _ begin_
    apply bounded
    intro inside
    exact (layout.missed inside miss).forward begin_
  · exact fun only_ _ ih => single only_ ih
  · intro pc e i v one _ ih
    apply bounded
    intro inside
    exact bypass (layout.shortcut _ inside _ one) ih
  · exact fun rs order _ picked ih => rows order ih picked
  · exact .entry
  · exact fun hit => .store ⟨found hit,.inl hit⟩
  · exact fun hit _ ih => .copy (found hit) ih
  · exact fun miss _ ih => .keep (fun _ => skipped miss) ih

theorem expand_input {path : Routes cfg} (layout : Layout cfg) (src : Incoming cfg e i key) : Sends path e i key := by
  cases src with
  | entry => exact .entry
  | write hit => exact .store ⟨found hit,.inl hit⟩
  | copied hit earlier => exact .copy (found hit) (expand layout earlier)
  | kept miss earlier => exact .keep (fun _ => skipped miss) (expand layout earlier)

end ViveProofs.Optimization.Naming.Dynamic
