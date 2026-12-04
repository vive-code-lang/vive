-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A count endpoint in the ordinary grammar undergoes
    ordinary expression inference. A local endpoint can
    only denote a name available in the lexical scope. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def host (v : Ty) := v matches .host _ | .hostSlice _
def endpoint (e : Expr) : Solve Var := do
  if let .name n := e then
    if (← typeOf (← lookup n).var).any host then
      atSite e.site "S_TYPE" "count iteration requires a zero-based numeric domain"
  expression e

private def namedEnd (n : Token) (l : Local) : Solve Var := do
  if (← typeOf l.var).any host then
    atSite (Expr.name n).site "S_TYPE" "count iteration requires a zero-based numeric domain"
  expression (.name n)

private theorem name_action (n : Token) : endpoint (.name n) = (lookup n >>= namedEnd n) := by
  simp only [endpoint,namedEnd,bind_assoc]
  rfl

private theorem same_name (ctx : Context allowed q) (n : Token) (l : Local) :
    Defines variableRead q (world q) (typing (.name n) q.path) (namedEnd n l q) := by
  obtain ⟨ty,z,read,step,preserve,good⟩ := typeOf_stable ctx.ready l.var
  have normal : ty.any host = false := by
    cases ty
    · rfl
    rename_i v
    obtain ⟨m,e⟩ := (good v rfl).1
    simp [e,host]
  have eq : namedEnd n l q = expression (.name n) none z := by
    simp [namedEnd,Bind.bind,EStateM.bind,read,normal]
    rfl
  rw [eq]
  have result := (Term.name (name := n)).read.value z (ctx.after step)
  exact (result.congr (by simp [basis,same_world step.same,step.same.path])).enter step preserve

theorem read_end (ctx : Context allowed q) (shape : Term allowed e) :
    Defines variableRead q (world q) (typing e q.path) (endpoint e q) := by
  cases e
  case name n =>
    rw [name_action]
    let key := typing (.name n) q.path
    have first : Defines localRead q (world q) key (lookup n q) :=
      (lookup_defines ctx.ready n).congr (by simp [key,typing,name_iff,world])
    let after : Rule (World × Ty) Ty := fun g => key g.1
    have r := Defines.bind (next := namedEnd n) (after := after) (right := variableRead) ctx.captures first (by
      intro loc z _ h
      exact (same_name (ctx.after h.state) n loc).congr (by simp [after,key,extended,h.state.same.path,same_world h.state.same]))
    exact r.congr (by
      simp [Rule.then,after,key,typing,name_iff,Rule.local,and_assoc,exists_and_left,exists_and_right]
      exact fun _ _ val => ⟨_,val⟩)
  all_goals exact shape.read.value q ctx

end ViveProofs.Inference.Bodies.Blocks
