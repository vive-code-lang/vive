-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Chosen
import ViveProofs.Optimization.Naming.Occupied

/-! Occupancy tags interpret entry values and meet at each join of source frames. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

def mark (f : Frame) (i : Nat) := occupied f[i]!

def tag (key : Value) := key != .vacant

theorem initial (d : Proc) (code : Array Vive.Core.Instr) (calls keep) :
    mark (entry (env p d plan)) = Dynamic.initial (configuration d code calls keep) tag := by
  funext i
  let g := env p d plan
  change occupied (entry g)[i]! = tag (if (g.slots.map (·.live))[i]! then .input i else .vacant)
  simp only [entry,getElem!_def,Array.getElem?_mapIdx,Array.getElem?_map]
  cases state : g.slots[i]?
  · rfl
  rename_i s
  change occupied (if s.live then (g.roots i).elim .live .loan else .vacant) = tag (if s.live then .input i else .vacant)
  cases s.live <;> cases g.roots i <;> rfl

private theorem original (step : Check.Join.Below slot n x y) (yes : occupied y) : occupied x := by
  rcases step with eq | ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨read,_⟩
  · rwa [eq]
  · contradiction
  · rfl
  cases x <;> first | rfl | contradiction

theorem joined (merged : Check.joinLive slots a b = .ok out)
    (left : Check.MergeableFrame slots a) (right : Check.MergeableFrame slots b) :
    mark (out.getD a) = Dynamic.both Bool.and (mark a) (mark b) := by
  obtain ⟨size,_,sel⟩ := Check.joinLive_selected left.1 merged
  funext i
  change occupied (out.getD a)[i]! = (occupied a[i]! && occupied b[i]!)
  by_cases hi : i < slots.size
  case neg =>
    have l := left.1
    have r := right.1
    rw [getElem!_neg (out.getD a) i (by omega),getElem!_neg a i (by omega),getElem!_neg b i (by omega)]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  have ⟨one,two⟩ := Check.Join.chosen (sel i hi)
  exact ⟨fun ok => ⟨original one ok,original two ok⟩,fun h => chosen (sel i hi) (left.2 i hi) (right.2 i hi) h.1 h.2⟩

end ViveProofs.Optimization.Naming.Availability
