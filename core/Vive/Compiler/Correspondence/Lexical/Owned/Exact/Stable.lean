-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Difference

/-!
# Determinism along a recorded invocation

Only the requests in this tree require unique replies. If every
response of the replacement at those inputs agrees with the
recorded response, every completed invocation under that supplier
has the original result and tree.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def Demand.fixed (r : Demand σ) (supply : Supply σ) :=
  ∀ b out n k, supply r.name r.args r.before r.state b out n k →
    b = r.ok ∧ out = r.result ∧ n = r.after_ ∧ k = r.resumed

def Fixed (supply : Supply σ) (ds : List (Demand σ)) := ∀ d ∈ ds, d.fixed supply

private theorem Demand.agreement {a b : Demand σ} (same : a.input = b.input) (fixed : a.fixed supply) (used : b.met supply) :
    a = b := by
  cases a
  cases b
  simp only [input,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := fixed _ _ _ _ used
  rfl

theorem Difference.impossible {supplied : Supply σ} (d : Difference xs ys) (fixed : Fixed supplied xs) (used : Meets supplied ys) :
    False := by
  obtain ⟨_,x,y,_,_,rfl,rfl,same,diff⟩ := d.location
  exact diff (Demand.agreement same (fixed x (by simp)) (used y (by simp)))

theorem Records.stable {run : Runs p supply name args prior m h ok out n k} (info : Records run tree)
    (stable : Fixed other (tree.demands ⟨name,args,m,h,ok,out,n,k⟩))
    {new : Runs p other name args prior m h b cells mem host} (seen : Records new result) :
    b = ok ∧ cells = out ∧ mem = n ∧ host = k ∧ result = tree := by
  exact (info.comparison seen).resolve_right fun unequal => unequal.impossible stable seen.needs

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
