-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Model
import ViveProofs.Renderer.Copying.Bytes

/-! The bytes of a forward or reverse interval have the same offsets
    relative to their source and destination subranges. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {width start i src dst : Nat}

theorem fromPhysical (h : start + width ≤ r.n) (at_ : Inside width (r.part dst start width) x) :
    ∃ j, j < width ∧ r.point dst (start+j) = x := by
  cases reverse : r.reverse
  · refine ⟨x - dst - start,?_⟩
    simp [Region.point,Region.part,Inside,reverse] at *; omega
  · refine ⟨dst+r.n-1-start-x,?_⟩
    simp [Region.point,Region.part,Inside,reverse] at *; omega

theorem physical (h : start + width ≤ r.n) (k : i < width) :
    Inside width (r.part dst start width) (r.point dst (start+i)) := by
  cases rev : r.reverse <;> simp [Region.point,Region.part,Inside,rev] <;> omega

theorem shifted (h : start + width ≤ r.n) (from_ : offset + width ≤ r.n) (k : i < width) :
    r.part src offset width + (r.point dst (start+i) - r.part dst start width) = r.point src (offset+i) := by
  cases rev : r.reverse <;> simp [Region.point,Region.part,rev] <;> omega

theorem previous (h : start + width ≤ r.n) (k : i < start) :
    ¬Inside width (r.part dst start width) (r.point dst i) := by
  cases rev : r.reverse <;> simp [Region.point,Region.part,Inside,rev] <;> omega

theorem ahead (h : r.independent) (k : i < r.n) (earlier : j < i) :
    r.point r.src i ≠ r.point r.dst j := by
  cases rev : r.reverse <;> simp [Region.point,Region.independent,Region.distance,rev] at * <;> omega

theorem initial (k : i < r.distance) (small : i < r.n) (written : j < r.n) :
    r.point r.src i ≠ r.point r.dst j := by
  cases rev : r.reverse <;> simp [Region.point,Region.distance,rev] at * <;> omega

theorem delayed (h : 0 < r.distance) (k : r.distance ≤ i) (small : i < r.n) :
    r.point r.src i = r.point r.dst (i-r.distance) := by
  cases rev : r.reverse <;> simp [Region.point,Region.distance,rev] at * <;> omega

theorem separatedSeed (small : r.distance ≤ r.n) :
    Disjoint r.distance (r.lane 0 r.distance).src (r.lane 0 r.distance).dst := by
  cases rev : r.reverse <;> simp [Region.lane,Disjoint,Region.part,Region.distance,rev] at * <;> omega

theorem separatedRepeat (small : start + width ≤ r.n) (prefix_ : width ≤ start) :
    Disjoint width (r.repeatFrom start width).src (r.repeatFrom start width).dst := by
  cases rev : r.reverse <;> simp [Region.repeatFrom,Region.part,Disjoint,rev] <;> omega

theorem within (k : start + width ≤ r.n) :
    src ≤ r.part src start width ∧ r.part src start width + width ≤ src+r.n := by
  cases rev : r.reverse <;> simp [Region.part,rev] <;> omega

@[simp] theorem lane_whole : r.lane 0 r.n = r.whole := by simp [Region.lane,Region.part,Region.whole]

end ViveProofs.Renderer.Copying.Ordered
