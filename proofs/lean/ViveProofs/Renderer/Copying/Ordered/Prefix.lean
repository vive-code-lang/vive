-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Geometry

/-! A traversal prefix identifies every updated byte and the value
    before the traversal at each address outside the prefix. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

structure Prefix (r : Region) (seed wanted : Bytes α) (done : Nat) (heap : Bytes α) : Prop where
  seen : ∀ i < done, heap (r.point r.dst i) = wanted i
  outside : ∀ x, (∀ i < done, x ≠ r.point r.dst i) → heap x = seed x

variable {r : Region} {seed want heap result : Bytes α} {src offset done width : Nat}

theorem Prefix.start : Prefix r seed want 0 seed where
  seen := by omega
  outside := by intros; rfl

theorem Prefix.unique (a : Prefix r seed want done heap) (b : Prefix r seed want done result) : heap = result := by
  funext x
  by_cases inside : ∃ i < done, x = r.point r.dst i
  · obtain ⟨i,h,rfl⟩ := inside
    rw [a.seen _ h,b.seen _ h]
  · have free : ∀ i < done, x ≠ r.point r.dst i := fun i h e => inside ⟨i,h,e⟩
    rw [a.outside x free,b.outside x free]

theorem Prefix.step (was : Prefix r seed want done heap) (h : done+width ≤ r.n) (f : offset+width ≤ r.n)
    (value : ∀ i < width, heap (r.point src (offset+i)) = want (done+i)) :
    Prefix r seed want (done+width)
      ((Transfer.mk width (r.part src offset width) (r.part r.dst done width)).snapshot heap) := by
  constructor
  · intro j got
    change (if Inside _ _ _ then _ else _) = _
    by_cases prev : j < done
    · rw [if_neg (previous h prev)]
      exact was.seen j prev
    · have eq : j = done + (j-done) := by omega
      have k : j - done < width := by omega
      rw [eq,if_pos (physical h k),shifted h f k]
      exact value _ k
  · intro x free
    have stay : ¬Inside width (r.part r.dst done width) x := by
      intro hit
      obtain ⟨i,k,eq⟩ := fromPhysical h hit
      exact free _ (by omega) eq.symm
    change (if Inside _ _ _ then _ else _) = _
    rw [if_neg stay]
    exact was.outside x (fun i h => free i (by omega))

def Extends (r : Region) (seed want : Bytes α) (width : Nat) :=
  ∀ done heap, Prefix r seed want done heap → done + width ≤ r.n →
    ∀ i < width, heap (r.point r.src (done+i)) = want (done+i)

private theorem sequence (one : Extends r seed want width) (was : Prefix r seed want done heap)
    (h : done + k*width = r.n) : Prefix r seed want r.n (lanes r width k done heap) := by
  induction k generalizing done heap with
  | zero => simpa [lanes,←h] using was
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have fit : done+width ≤ r.n := by omega
    exact ih (was.step fit fit (one _ _ was fit)) (by omega)

theorem Prefix.all (one : Extends r seed want width) (h : k*width = r.n) :
    Prefix r seed want r.n (original r width k seed) :=
  sequence one .start (by simpa using h)

end ViveProofs.Renderer.Copying.Ordered
