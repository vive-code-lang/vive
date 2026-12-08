-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Comparison
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop
import ViveProofs.Renderer.Views.Pointers

namespace ViveProofs.Renderer.Views
open Vive Core Reference Library.Bytes.Order Guard
open C.Views (equalBytes)

private theorem dataFor (h : Encodes d v) (live : Backed m v) (nz : v.length ≠ 0) :
    d.data = some ⟨v.region.stored?.get h.external,v.start⟩ ∧ m.regions[v.region.stored?.get h.external]? = some m.regions[v.region]! ∧
      v.start + v.length ≤ m.regions[v.region]!.size := by
  have valid := live.resolve_left nz
  refine ⟨h.location.resolve_right (fun absent => nz absent.2),?_,valid.2.1⟩
  obtain ⟨r,_,_,rfl⟩ := h.stored
  have bound : r < m.regions.size := valid.1
  change m.regions[r]? = some m.regions[r]!
  rw [getElem?_pos m.regions _ bound,getElem!_pos m.regions _ bound]

theorem compareBytes (ha : Encodes a x) (hb : Encodes b y) (hx : Backed m x) (hy : Backed m y) :
    equalBytes m.regions a b = some (same ⟨x,y,m⟩) := by
  let p : Pair := ⟨x,y,m⟩
  change equalBytes m.regions a b = some (same p)
  by_cases len : x.length = y.length
  · by_cases z : x.length = 0
    · have yes : same p := (same_iff p).mpr ⟨len,by simp [p,Pair.common,z]⟩
      simp [equalBytes,ha.length,hb.length,←len,z,yes]
    obtain ⟨left,region,aa⟩ := dataFor ha hx z
    obtain ⟨right,other,bb⟩ := dataFor hb hy (len ▸ z)
    rw [←len] at bb
    simp only [equalBytes,ha.length,hb.length,←len,ne_eq,not_true_eq_false,if_neg z,left,right,region,other,
      guard,aa,bb,and_self,↓reduceIte,bind,pure,Option.pure_def,Option.some_bind,Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [same_iff,List.all_eq_true]
    simp [p,Pair.common,Pair.a,Pair.b,Library.Bytes.byte,len]
  · have no : same p = false := Bool.eq_false_iff.mpr fun h => len ((same_iff p).mp h).1
    simp [equalBytes,ha.length,hb.length,len,no]

end ViveProofs.Renderer.Views
