-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Translation
import ViveProofs.Renderer.Motion.Affine
import ViveProofs.Renderer.Motion.Bindings
import ViveProofs.Renderer.Motion.Mutation

/-! A destination translated by a constant receives precisely its
    old word plus that constant in the ring of 64-bit words. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {f : Fragment} {v : UInt64}

theorem translated (shift : Translation n p (.transfer f) delta) (facts : Facts n a s)
    (base : s (a p) = some (cell v)) (ran : f.exec a s = some out) :
    out.store = put s (a p) (cell (v+delta)) := by
  cases shift with
  | write q e next form one =>
    have val := affine facts form base
    rw [coefficients,one,UInt64.one_mul] at val
    change ((e.eval (get a s)).bind fun x =>
      ((State.enter [] s).write a (.outer p) x.val).bind (fun st => some (Exit.mk next st.store))) = some out at ran
    rw [val] at ran
    change (((State.enter [] s).write a (.outer p) (v+q.offset).toNat).bind fun st => some (Exit.mk next st.store)) = some out at ran
    rw [wrote base] at ran
    exact congrArg Exit.store (Option.some.inj ran).symm

theorem restored (hit : (restored? n (.transfer f)).isSome) (facts : Facts n a s)
    (ran : f.exec a s = some out) : out.store = s := by
  obtain ⟨⟨key,known,eq⟩, _⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨v,hv⟩ := cells facts _ known
  rw [translated eq facts hv ran,UInt64.add_zero]
  funext i
  by_cases same : a key = i
  · subst i; simp [put,hv]
  · simp [put,same]

end ViveProofs.Renderer.Motion
