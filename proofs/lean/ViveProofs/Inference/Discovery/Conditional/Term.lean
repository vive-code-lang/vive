-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Arguments
import ViveProofs.Inference.Discovery.Conditional.Projection

/-! Generate conditional equations from names, aliases, nested
    monomorphic calls and projections passed as actual arguments
    or returned directly. Ordinary scalar expressions contribute
    their existing source equations. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

/-- The second slot identifies expressions whose result aliases
    an original signature cell. Its identity is usable as a
    projection receiver or in a following lexical binding. -/
inductive Term (lang : Language) (vars : Variables) : Expr → Option Var → Option Var → Clauses → Prop where
  | name (hit : vars[t.text]? = some v) :
      Term lang vars (.name t) expected (some v) [connects v expected]
  | scalar (shape : Static lang vars.keys e) :
      Term lang vars e expected none [ordinary lang vars e expected]
  | project (op : Projection) (plain : Ordinary e) (source : Term lang vars e none (some v) rs) :
      Term lang vars (op.read e) (some w) none (rs ++ [component (op.select lang.calls.env) v w])
  | procedure (single : Unambiguous lang t) (head : Calls.Named lang.calls t (.procedure f)) (count : args.size = f.params.size)
      (children : ∀ a ∈ (pairs args f).zipIdx, Term lang vars a.1.1 (some (actual a.1)) none (cs a.2)) :
      Term lang vars (.call t args) expected (some f.result) (clauses (pairs args f) cs ++ [connects f.result expected])
  | forget (child : Term lang vars e expected (some v) rs) : Term lang vars e expected none rs

theorem project_term (op : Projection) (plain : Ordinary e) (h : Produces lang vars e none (some v) rs) :
    Produces lang vars (op.read e) (some w) none (rs ++ [component (op.select lang.calls.env) v w]) := by
  intro n old q ins allocated defer
  let pair := probe e none false q
  let select := op.select lang.calls.env
  have source := h q ins (by simp [Allocated]) false
  have same : pair.2.types = lang.calls.env := congrArg (fun l : Language => l.calls.env) (source.after ins).language
  have eq : probe (op.read e) (some w) defer q = PrivateInputs.project v select (some w) pair.2 := by
    rw [probe_projection op plain]
    change PrivateInputs.project pair.1 (op.select pair.2.types) _ _ = _
    rw [source.value,same]
  rw [eq]
  have used := component_step source.size source.growth.bounded (source.slot v rfl) (allocated w rfl) select
  have loc := (project_reads (v := v) (select := select) source.growth.bounded (allocated.grow source.size)).locals
  exact ⟨source.toStep.then used,by simp [Allocated],by simp,loc.trans source.locals⟩

theorem Term.produces (h : Term lang vars e expected ref cs) : Produces lang vars e expected ref cs := by
  induction h with
  | name hit =>
    intro n old q ins allowed defer
    rw [probe_name (ins.locals.symm ▸ hit)]
    exact attach_step ins.size ins.bounded (ins.frame.locals _ _ hit) allowed
  | scalar shape => exact fun q ins slots defer => static_step ins shape slots defer
  | project op plain _ ih => exact project_term op plain ih
  | procedure one head _ _ children => exact Conditional.procedure one head _ children
  | forget _ ih =>
    intro n old q ins allowed defer
    have result := ih q ins allowed defer
    exact ⟨result.toStep,by simp [Allocated],by simp,result.locals⟩

end ViveProofs.Inference.Discovery.Conditional
