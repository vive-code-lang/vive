-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Agreement

/-! Installing a fresh layout preserves the equations for every
    earlier row. A topological traversal realizes the unique complete
    solution of the record and sum representation equations. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

def Installed (e : TypeEnv) :=
  ∀ k ∈ e.layouts, e.layouts[k]? = formula e k ∧ Available e e.layouts k

theorem Available.install (h : Available e e.layouts k) (n) :
    Available (Values.install e n) (Values.install e n).layouts k := by
  intro c dep
  exact Std.HashMap.mem_insert.mpr (.inr (h c dep))

theorem Installed.install (h : Installed e) (key : Vertex e n) (fresh : n ∉ e.layouts)
    (fields : Available e e.layouts n) : Installed (Values.install e n) := by
  intro k mem
  change k ∈ e.layouts.insert n _ at mem
  by_cases eq : n = k
  · subst k
    refine ⟨?_,fields.install n⟩
    rw [formula_update key fresh fields,measured key fresh fields]
    exact Std.HashMap.getElem?_insert_self
  · have old : k ∈ e.layouts := by simpa [eq] using mem
    obtain ⟨saved,uses⟩ := h _ old
    refine ⟨?_,uses.install n⟩
    rw [formula_update key fresh uses,←saved]
    simp [Values.install,Std.HashMap.getElem?_insert,eq]

theorem Installed.satisfies (h : Installed e) (full : Complete e) : Satisfies e := by
  intro k
  by_cases hold : k ∈ e.layouts
  · exact (h k hold).1
  · rw [Std.HashMap.getElem?_eq_none hold,formula_none.mpr (fun m => hold (full k m))]

theorem Satisfies.same (h : Satisfies e) (shape : valueTypes e = valueTypes f) (cache : e.layouts = f.layouts) :
    Satisfies f := by
  intro k
  rw [←cache,h k]
  exact congruent shape (fun t _ => reads shape t (by rw [cache];simp))

theorem realize (w : Walk ps env q i xs last final_) (shape : valueTypes env = valueTypes e)
    (order : Topological e pre xs) (seen : ∀ k, k ∈ env.layouts ↔ k ∈ pre)
    (stored : Installed env) : Installed last := by
  induction w generalizing pre with
  | stop _ => exact stored
  | @step i env _ _ _ q live _ ih =>
    obtain ⟨key,fresh,deps,next⟩ := order
    let n := q.ready[i]
    have v : Vertex env n := by change Vertex (valueTypes env) n; rw [shape]; exact key
    have r : Available env env.layouts n := by
      intro t dep
      change Dependency (valueTypes env) t n at dep
      rw [shape] at dep
      exact (seen t).mpr (deps _ dep)
    refine ih shape next ?_ (stored.install v (mt (seen n).mp fresh) r)
    intro k
    simp only [Values.install,Std.HashMap.mem_insert,beq_iff_eq,seen,List.mem_cons]
    rw [eq_comm]

/-- The final cache satisfies the representation equations at every
    name, with no entry for a name outside the declared aggregates. -/
theorem equations (h : Ordered e ls) : Satisfies {e with layouts := ls} := by
  obtain ⟨idx,xs,last,q,_,c,_,out⟩ := h.sequence
  have local_ := realize (e := e) c.walk rfl c.order (by simp [valueTypes]) (by simp [Installed,valueTypes])
  have shape : valueTypes last = valueTypes e := by rw [c.walk.layout];rfl
  have full : Complete last := by
    intro k mem
    apply (c.cache k).mpr
    change Vertex (valueTypes last) k at mem
    rw [shape] at mem
    exact ⟨mem,h.finite.apply k⟩
  exact (local_.satisfies full).same (f := {e with layouts := ls}) shape out

theorem unique (h : Ordered e ls) (other : Satisfies {e with layouts := alt}) (k : String) :
    ls[k]? = alt[k]? :=
  (equations h).unique other rfl h.finite k

end ViveProofs.Surface.Layout.Representation
