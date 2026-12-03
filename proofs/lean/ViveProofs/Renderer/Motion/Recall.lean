-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Facts
import ViveProofs.Renderer.Peeling.Edges
import ViveProofs.Renderer.Peeling.Writes

/-! An occurrence of a cached load may stand for its recorded
    expression. That substitution preserves the whole assignment. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {p : Plan} {n : Need}

theorem recalled (facts : Facts n a s) (e : Expr) :
    (n.expand e).eval (get a s) = e.eval (get a s) := by
  unfold Need.expand
  split
  next key =>
    split
    next m found =>
      obtain ⟨_,at_,rhs⟩ := facts.saved m (List.mem_of_find?_eq_some found)
      have eq : m.key = key := by simpa using List.find?_some found
      rw [←eq]
      exact rhs.trans (load at_).symm
    next => rfl
  next => rfl

theorem body (facts : Facts n a s) (f : Fragment) : (n.body f).exec a s = f.exec a s := by
  unfold Need.body
  split
  next dst e l =>
    have eq := recalled facts e
    unfold get at eq
    simp only [Fragment.exec,executeWith,List.foldr,Action.exec,eq]
  next => rfl

private theorem retains (h : p.keeps a pc b) (ok : Ready p.keys (p.need pc) a s)
    (edge : label ∈ Vive.C.Scalar.Peeling.edges b)
    (same : ∀ i, Vive.C.Scalar.Peeling.Stable a i b → t i = s i) :
    Ready p.keys (p.need label) a t :=
  maintained (h _ edge).1 (fun x hx => same _ ((h _ edge).2 x hx)) ok

theorem reaches (h : p.keeps a pc (.transfer f)) (ok : Ready p.keys (p.need pc) a s)
    (ran : f.exec a s ops = some out) : Ready p.keys (p.need out.label) a out.store :=
  retains h ok (Peeling.edge ran) fun _ stable => Peeling.preserved stable ran

abbrev Receipt (p : Plan) (site : Invocation) (a : Address) (s : Store) :=
  ∀ flag out, Ready p.keys (p.need (site.exit flag)) a (site.restore a s out)

theorem lends (h : p.keeps a pc (.call site)) (ok : Ready p.keys (p.need pc) a s) : Receipt p site a s := by
  intro flag out
  apply retains h ok (Peeling.exit_edge site flag)
  intro i hit
  change site.referent a i = none at hit
  simp [Invocation.restore,hit]

end ViveProofs.Renderer.Motion
