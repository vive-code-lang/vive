-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Prior

/-! A replacement generates the value's constraints under
    the destination type and one assignability restriction
    for that position. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Assign

private def committed (c : Config) (n : Token) : Rule (World × Ty) Bool :=
  fun g b ds => b = false ∧ ds = [assignUse c n g.2]

private theorem commit_spec (r : Ready q) (bound : i < q.store.size) :
    Defines (unchanged Bool) q (against q i) (committed (config q) n) (commit n e i q) := by
  let item := (q.path,Constraint.assignable n.toSite i)
  let z := {q with stored := q.stored.insert e.site.key, constraints := q.constraints.push item}
  have run : commit n e i q = .ok false z := rfl
  have state : Change q z [item] :=
    ⟨⟨r.valid,r.boolean,r.anchors,r.bindings⟩,rfl,Nat.le_refl _,by simp [z],
      by simpa [Inference.Scoped,item,Constraint.subject,z] using bound,fun _ m => m⟩
  rw [run]
  refine ⟨[item],state,trivial,fun σ _ => ⟨rfl,rfl⟩,?_⟩
  rintro σ _ _ m ⟨rfl,rfl⟩
  exact ⟨σ,m,AgreesOn.refl _ _,rfl,rfl⟩

private theorem resolved_spec (r : Ready q) (nr : NoRecords q.env) (bound : l.var < q.store.size) :
    Defines (unchanged Bool) q (against q l.var) (committed (config q) n) (resolved n e l open_ rhs q) := by
  obtain ⟨z,eq,_,step,keep⟩ := finish r nr n e l open_ rhs
  rw [eq]
  have result := commit_spec (n := n) (e := e) step.ready (Nat.lt_of_lt_of_le bound step.size)
  rw [stable step.same] at result
  exact (result.congr (by simp [against,same_world step.same])).enter step keep

def checked (c : Config) (n : Token) (e : Expr) : Rule (World × Ty) Bool :=
  fun g b ds => ∃ xs, Typed c.path g.1 e g.2 xs ∧ b = false ∧ ds = xs ++ [assignUse c n g.2]

private theorem value_spec (h : Term allowed e) (ctx : Context allowed q) (nr : NoRecords q.env) (bound : l.var < q.store.size) :
    Defines (unchanged Bool) q (against q l.var) (checked (config q) n e) (value n e l open_ q) := by
  have val := h.read.expected q _ ctx bound
  let next : Rule ((World × Ty) × Ty) Bool := fun g => committed (config q) n g.1
  have result := Defines.bind (next := resolved n e l open_) (right := unchanged Bool) (after := next)
    ((basis allowed).captureType ctx bound) val (by
      intro v z _ used
      have release := resolved_spec (n := n) (e := e) (l := l) (open_ := open_) (rhs := v) used.state.ready
        (used.state.same.env.symm ▸ nr) (Nat.lt_of_lt_of_le bound used.state.size)
      rw [stable used.state.same] at release
      exact release.congr (by simp [against,Basis.withType,basis,next,same_world used.state.same,extended]))
  exact result.congr (by
    simp [Rule.then,contextual,typing,committed,checked,next,config,against,basis,Basis.withType,and_assoc]
    intro σ ds
    exact ⟨fun ⟨_,xs,ok,eq,uses⟩ => ⟨xs,eq ▸ ok,uses⟩,fun ⟨xs,ok,uses⟩ => ⟨_,xs,ok,rfl,uses⟩⟩)

theorem source_spec (h : Term allowed e) (ctx : Context allowed q) (nr : NoRecords q.env) (bound : l.var < q.store.size) :
    Defines (unchanged Bool) q (against q l.var) (checked (config q) n e) (source n e l q) := by
  obtain ⟨z,b,eq,_,step,keep⟩ := start ctx.ready n e l
  rw [eq]
  have result := value_spec (n := n) (open_ := b) h (ctx.after step) (step.same.env.symm ▸ nr)
    (Nat.lt_of_lt_of_le bound step.size)
  rw [stable step.same] at result
  exact (result.congr (by simp [against,same_world step.same])).enter step keep

end Assign

end ViveProofs.Inference.Bodies.Blocks
