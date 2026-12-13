-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Schedule
import ViveProofs.Renderer.Copying.Ordered.Geometry

/-! Every call reads a subrange of one of the original arrays and
    writes a subrange of the destination. A disjoint copy has
    separate arguments and a temporary fits its eight-byte buffer. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

def Portion (r : Region) (base p n : Nat) := base ≤ p ∧ p+n ≤ base+r.n

def Requires (c : Call) :=
  match c.routine with
  | .disjoint => Disjoint c.n c.src c.dst
  | .temporary => c.n ≤ 8
  | .move => True
  | .fill first => first < c.n

structure Safe (r : Region) (c : Call) : Prop where
  source : Portion r r.src c.src c.n ∨ Portion r r.dst c.src c.n
  target : Portion r r.dst c.dst c.n
  requires : Requires c

def Fitted (r : Region) (calls : List Call) := ∀ c ∈ calls, Safe r c

variable {r : Region} {c : Call}

theorem Safe.effect (bound : r.n < 2^64) (legal : Safe r c) (heap : Bytes α) :
    Call.apply expected heap c = c.snapshot heap := by
  obtain ⟨⟨n,src,dst⟩,kind⟩ := c
  obtain ⟨_,target,rule⟩ := legal
  change r.dst ≤ dst ∧ dst+n ≤ r.dst+r.n at target
  cases kind
  · have same := transfer (show n*1 ≤ 2^64-1 by omega)
      (show Disjoint (n*1) src dst from by simpa [Requires] using rule) heap
    change expected.transfer (2^64-1) n 1 src dst heap = copied n src dst heap
    simpa using same
  · rfl
  · rfl
  · rfl

theorem Safe.lane (fit : done+w ≤ r.n) (use_ : Requires ⟨r.lane done w,kind⟩) : Safe r ⟨r.lane done w,kind⟩ :=
  ⟨.inl (within fit),within fit,use_⟩

theorem Safe.whole (use_ : Requires ⟨r.whole,kind⟩) : Safe r ⟨r.whole,kind⟩ := by
  rw [←lane_whole] at use_ ⊢
  exact .lane (by omega) use_

theorem Safe.seed (fit : r.distance ≤ r.n) : Safe r ⟨r.lane 0 r.distance,.disjoint⟩ :=
  .lane (by omega) (separatedSeed fit)

theorem Safe.reuse (fit : done+w ≤ r.n) (prev : w ≤ done) : Safe r ⟨r.repeatFrom done w,.disjoint⟩ :=
  ⟨.inr (within (show 0+w ≤ r.n by omega)),within fit,separatedRepeat fit prev⟩

theorem Fitted.empty : Fitted r [] := by simp [Fitted]

theorem Fitted.cons (first : Safe r c) (tail : Fitted r cs) : Fitted r (c::cs) :=
  List.forall_mem_cons.mpr ⟨first,tail⟩

theorem Safe.run (ok : Safe r c) (size_ : r.n < 2^64) (heap : Bytes α) (tail : List Call) :
    execute expected (c::tail) heap = execute expected tail (c.snapshot heap) := by
  rw [execute,List.foldl_cons,ok.effect size_]; rfl

structure Corresponds (r : Region) (schedule : Option (List Call)) (work : Bytes α → Bytes α) : Prop where
  realizes : ∃ cs, schedule = some cs ∧ Fitted r cs ∧ ∀ heap, execute expected cs heap = work heap

end ViveProofs.Renderer.Copying.Ordered
