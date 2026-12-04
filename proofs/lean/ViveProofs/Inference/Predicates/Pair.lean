-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Predicates.Rules
import ViveProofs.Inference.Predicates.Context

/-! Equality operands share a nominal type. In the ordinary
    profile the check imposes the scalar restriction before
    emitting the Boolean result. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

def test (s : Site) (i : Var) : Solve Var := do
  if (←typeOf i) != some .text then require (.scalar s i)
  note s (←fresh (some boolTy))

def pair (t : Token) (i j : Var) := unify t.toSite i j >>= fun _ => test t.toSite i

private def simple (s : Site) (i : Var) : Solve Var := do
  require (.scalar s i)
  note s (←fresh (some boolTy))

private theorem plain (ctx : Ready q) (site : Site) (i : Var) : ∃ z, test site i q = simple site i z ∧
    Change q z [] ∧ ∀ σ, Model q.store σ → Model z.store σ := by
  obtain ⟨ty,z,run,step,keep,good⟩ := typeOf_stable ctx i
  have ok : ty ≠ some .text := by
    intro eq
    obtain ⟨n,bad⟩ := (good .text eq).1
    cases bad
  refine ⟨z,?_,step,keep⟩
  unfold test
  simp only [Bind.bind,EStateM.bind,run,bne_iff_ne,if_pos ok]
  rfl

private theorem checked (ctx : Ready q) (lt : i < q.store.size) (rt : j < q.store.size) (s : Site) :
    Defines variableRead q (pairRead i j)
      (Rule.prepend (firstDemand q.path s .scalar) (Rule.value fun _ => boolTy)) (simple s i q) := by
  have use := requirement_defines (site := s) (kind := .scalar) (ctx := pairRead i j) ctx lt Prod.fst (fun _ => rfl)
  apply Defines.prepend (pair_read lt rt) use
  intro z _ next
  have f := fresh_defines (ctx := pairRead i j) (want := some boolTy) next.ready (by simpa using next.ready.boolean)
  exact (f.note s).congr (by simp [Rule.anchor,Rule.value,eq_comm])

theorem paired (op : Token) : GeneratesTwo (pair op) (equalRule op) := by
  intro q i j r a b
  let after := Rule.prepend (firstDemand q.path op.toSite .scalar) (Rule.value fun _ => boolTy)
  have eq := equate_defines (site := op.toSite) (ctx := pairRead i j) (e := .equal i j)
    (predicate := equalTypes) r ⟨a,b⟩ trivial (fun _ => Iff.rfl)
  have h := Defines.guarded (next := test op.toSite i) (dec := variableRead) (after := after) (pair_read a b) eq (by
    intro z _ next
    obtain ⟨u,e,more,keep⟩ := plain next.ready op.toSite i
    rw [e]
    have step := next.then more
    have made := checked more.ready (Nat.lt_of_lt_of_le a step.size) (Nat.lt_of_lt_of_le b step.size) op.toSite
    rw [step.same.path] at made
    exact made.enter more keep)
  exact h.congr (by simp [after,Rule.guarded,Rule.prepend,Rule.value,firstDemand,equalRule,equalTypes,pairRead,and_assoc,and_comm])

end ViveProofs.Inference.Predicates
