-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Reduction

/-! A replacement reads the established destination type.
    An open destination records the two variable references
    under the current procedure for later reconciliation. -/
namespace ViveProofs.Inference.Discovery.Replacement
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot replacement observe probe allocate)

def remember (q : Snapshot old) (dst src : Var) :=
  let deferred := q.deferred.alter q.pending.queue.current fun edges => some ((dst,src)::edges.getD [])
  {q with deferred}

def read (q : Snapshot old) (dst : Var) (e : Expr) (ty : Option Ty) :=
  match ty with
  | some t =>
    let pair := allocate (some t) q
    (probe e (some pair.1) false pair.2).2
  | none =>
    let pair := probe e none false q
    remember pair.2 dst pair.1

theorem replacement_of {q : Snapshot old} {name : Token} (has : q.locals[name.text]? = some dst) :
    (replacement name e q).2 = read (observe dst q).2 dst e (observe dst q).1 := by
  unfold replacement
  simp only [state_bind,state_get,has]
  generalize obs : observe dst q = pair
  obtain ⟨ty,z⟩ := pair
  cases ty <;> rfl

theorem replacement_missing {q : Snapshot old} {name : Token} (no : q.locals[name.text]? = none) :
    (replacement name e q).2 = (probe e none false q).2 := by
  unfold replacement
  simp only [state_bind,state_get,no]; rfl

theorem observed {q : Snapshot old} (i : Var) : (observe i q).1 = (cell (q.forest.find i).forest.nodes (q.forest.find i).index).type := rfl

end ViveProofs.Inference.Discovery.Replacement
