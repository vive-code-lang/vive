-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Bounds
import ViveProofs.Inference.Models
import ViveProofs.Parser.Pass

/-! A successful operation check restricts the published interval by
    its semantic use at the uniquely determined type. The resulting
    requirements describe all admissible legal domains, including
    when expression generation used a rigid symbolic binder. -/

namespace ViveProofs.Inference.Package.Intervals

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements
open Unification (Store)
open ViveProofs.Parser (Reads reads_bind)

abbrev Checks := List (String × Constraint)
def Permits (q : Problem) (s : Store) (cs : Checks) (d : NumericDomain) :=
  ∀ c ∈ cs, Use q (Model s) c.2 d

private structure Uses (q : Problem) (cs : Checks) (z : Problem) : Prop where
  model : Model z.store = Model q.store
  env : z.env = q.env
  binder : z.binder? = q.binder?
  bounds : Bounds q.needs → Bounds z.needs
  interval : ∀ d, Legal d → (z.needs.accepts d ↔ q.needs.accepts d ∧ Permits q q.store cs d)

private theorem Uses.append (h : Uses q xs u) (k : Uses u ys z) : Uses q (xs++ys) z := by
  refine ⟨k.model.trans h.model,k.env.trans h.env,k.binder.trans h.binder,k.bounds ∘ h.bounds,?_⟩
  intro d ok
  rw [k.interval d ok,h.interval d ok]
  have rule : Permits u u.store ys d = Permits q q.store ys d := by
    unfold Permits Use
    rw [h.model,h.env,h.binder]
  rw [rule, and_assoc]
  simp only [Permits,List.forall_mem_append]

private theorem one (ok : Reads (checkConstraint path c) q () z) : Uses q [(path,c)] z := by
  unfold Reads checkConstraint at ok
  dsimp only at ok
  cases typ : (q.store.typeOf c.subject.2).1 <;> simp only [typ] at ok
  · cases ok
  rename_i t
  cases hit : c.checkType q.env q.binder? q.needs t <;> simp only [hit] at ok
  · rename_i reason
    cases reason; cases ok
  rename_i post
  cases ok
  have model : Model (q.store.typeOf c.subject.2).2 = Model q.store :=
    funext (fun σ => propext ((q.store.forest.find _).preserves.models σ))
  refine ⟨model,rfl,rfl,(·.check hit),?_⟩
  intro d legal
  have criterion := checkType_exact c q.env q.binder? q.needs t legal
  have unique (u : Ty) : (∀ σ, Model q.store σ → σ c.subject.2 = u) ↔ t = u := by
    rw [← Unification.known_iff]
    change (q.store.typeOf c.subject.2).1 = some u ↔ _
    rw [typ,Option.some.injEq]
  simpa [hit,Permits,Use,unique] using criterion

private theorem many (ok : Reads (checkUses cs) q () z) : Uses q cs.toList z := by
  let f := fun (_ : Unit) (entry : String × Constraint) => checkConstraint entry.1 entry.2
  have all (xs : Checks) (q : Problem) (ok : Reads (xs.foldlM f ()) q () z) : Uses q xs z := by
    induction xs generalizing q with
    | nil =>
      cases ok
      exact ⟨rfl,rfl,rfl,id,by simp [Permits]⟩
    | cons x xs ih =>
      rw [List.foldlM_cons, reads_bind] at ok
      obtain ⟨_,u,first,tail⟩ := ok
      exact (one first).append (ih u tail)
  apply all cs.toList q
  rw [Array.foldlM_toList]
  exact ok

/-- The final solver model must assign each demanded subject one
    type. The interval supports all of the operations at those types. -/
def Requirements (q : Problem) (s : Store) := Permits q s q.constraints.toList

theorem solved (ok : Reads solveConstraints q () z) :
    (Bounds q.needs → Bounds z.needs) ∧
      ∀ d, Legal d → (z.needs.accepts d ↔ q.needs.accepts d ∧ Requirements q z.store d) := by
  unfold Reads solveConstraints at ok
  cases val : Defaults.solve q.store q.defaults with
  | error e => rw [val] at ok; cases ok
  | ok s =>
    simp only [val] at ok
    have h := many ok
    refine ⟨h.bounds,fun d legal => ?_⟩
    have eq := h.model
    change Model z.store = Model s at eq
    unfold Requirements Permits
    rw [eq]
    exact h.interval d legal

end ViveProofs.Inference.Package.Intervals
