-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Result

/-! Finalizing a monomorphic row preserves all the
    shared facts used by later rows, including the
    initial requirements of the constant evaluator. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open scoped Persistence
open Persistence (signature Preserving)
open ViveProofs.Parser (Reads)

structure Frame (q z : Problem) : Prop where
  store : Output.ReadOnly q z
  env : z.env = q.env
  binder : z.binder? = q.binder?
  needs : z.needs = q.needs

theorem Frame.refl (q) : Frame q q := ⟨.fixed rfl rfl rfl,rfl,rfl,rfl⟩
theorem Frame.then (a : Frame q z) (b : Frame z w) : Frame q w :=
  ⟨a.store.then b.store,b.env.trans a.env,b.binder.trans a.binder,b.needs.trans a.needs⟩

theorem Frame.same (h : Frame q z) : Final z = Final q := by
  funext row σ f
  have look : signature z row.work = signature q row.work := by rw [signature,h.store.signatures]; rfl
  have values_ : ground z row σ = ground q row σ := by simp only [ground,look,fold,h.env,h.binder,h.needs]
  simp only [Final,values_,required,look,unchanged h.store]

private theorem sections (q : Problem) (row : Inferred) (no : q.binder? = none) :
    Preserving (read row (signature q row.work) >>= continuation q row) := by
  unfold read continuation Inferred.resolveSites Inferred.resolveBindings resolveParameter result update
  simp only [no,Option.isSome_none,Bool.false_eq_true,if_false]
  retains_types

theorem finish_frame {q : Problem} (free : q.binder? = none) (ok : Reads (Elaboration.finish row) q f z) : Frame q z := by
  have output := (Output.finalize row).success ok
  unfold Reads at ok
  rw [stages] at ok
  have prog := (sections q row free).building ok
  exact ⟨output,prog.env,prog.carries.binder,prog.needs⟩

end ViveProofs.Inference.Bodies.Finalization
