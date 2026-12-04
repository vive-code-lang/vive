-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Hoisted.Model
import ViveProofs.Renderer.Views.Iteration.Slots

/-! Installing a Boolean flag creates no new heap reference.
    Its read is the exact Boolean result of the preheader. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive C.Views C.Views.Hoisted
open Renderer.Views.Motion (Retains)
variable {vars : Vars} {s : Slots}

def Stored (vars : Vars) (s : Slots) (n : Nat) (b : Bool) :=
  readWord s (vars.length+(n+2)) = some (bit b)

private theorem extend_ (h : vars.length ≤ s.size) (n : Nat) :
    Retains vars s (s ++ Array.replicate n (some (.word 0))) := by
  refine ⟨by simp; omega,fun i ok => Array.getElem?_append_left (by omega),?_⟩
  intro i k x got
  by_cases old : i < s.size
  · rwa [Array.getElem?_append_left old] at got
  · rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate] at got
    split at got <;> cases got

theorem written (h : vars.length ≤ s.size) (n b) :
    Retains vars s (write vars s n b) ∧ Stored vars (write vars s n b) n b := by
  let i := vars.length+(n+2)
  let padding := i+1-s.size
  let full := s ++ Array.replicate padding (some (.word 0))
  have prefix_ := extend_ h padding
  have room : i < full.size := by simp [full,padding]; omega
  have off : vars.length ≤ i := by simp [i]
  refine ⟨prefix_.trans (Motion.private_write prefix_.space off room),?_⟩
  change readWord (full.set! i (some (.word (bit b)))) i = _
  simp [readWord,Array.set!_eq_setIfInBounds,room]

theorem Stored.keep (h : Stored vars s n b) (eq : Iteration.Keeps vars s t) : Stored vars t n b :=
  (eq (n+2)).trans h

end ViveProofs.Renderer.Views.Hoisted
