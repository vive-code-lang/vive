-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Closure

/-! An accepted traversal visits every declared node once in a
    topological ordering. Well-foundedness also suffices for acceptance. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

theorem acc_missing (miss : ¬Vertex e k) : Acc (Dependency e) k :=
  Acc.intro _ (by simp [Dependency,absent_deps miss])

theorem Closure.accepts (h : Closure e idx xs last final_) :
    finish final_.pending last.layouts = .ok last.layouts ↔ WellFounded (Dependency e) := by
  rw [finish_iff]
  constructor
  · rintro ⟨_,all⟩
    constructor
    intro k
    by_cases key : Vertex e k
    · exact ((h.cache _).mp (all _ ((h.state.keyed _).mpr key))).2
    · exact acc_missing key
  · exact fun wf => ⟨rfl,fun k mem => (h.cache k).mpr ⟨(h.state.keyed k).mp mem,wf.apply _⟩⟩

theorem Closure.perm (h : Closure e idx xs last final_) (nd : Distinct e) (wf : WellFounded (Dependency e)) :
    xs.Perm (names e) := by
  apply List.perm_iff_count.mpr
  intro k
  by_cases v : Vertex e k
  · rw [count_one h.order.once (h.visited.mpr ⟨v,wf.apply _⟩), count_one nd ((vertex _).mpr v)]
  · rw [List.count_eq_zero.mpr (fun m => v (h.visited.mp m).1), List.count_eq_zero.mpr (mt (vertex _).mp v)]

theorem constructed (valid : Admissible e) (nd : Distinct e) (wf : WellFounded (Dependency e)) :
    ∃ ls, layoutValues e = .ok ls := by
  obtain ⟨idx,read⟩ := (index_iff (valueTypes e)).mpr valid
  obtain ⟨xs,last,final_,c⟩ := closure (index_model read) nd
  refine ⟨last.layouts,?_⟩
  rw [layoutValues,read]
  simp [c.walk.run_eq,c.accepts.mpr wf,bind,Except.bind,pure,Except.pure]

structure Ordered (e : TypeEnv) (out : LayoutTable) : Prop where
  legal : Admissible e
  finite : WellFounded (Dependency e)
  sequence : ∃ idx xs last q, index (valueTypes e) = .ok idx ∧ Closure e idx xs last q ∧
    xs.Perm (names e) ∧ last.layouts = out

theorem ordered (ok : layoutValues e = .ok ls) (nd : Distinct e) : Ordered e ls := by
  obtain ⟨idx,_,_,_,read,walk,eq,all⟩ := (layout_iff _).mp ok
  obtain ⟨xs,last,final_,c⟩ := closure (index_model read) nd
  have finish_ : finish final_.pending last.layouts = .ok ls := by
    rw [←c.walk.run_eq,walk.run_eq,eq,finish_iff]
    exact ⟨rfl,all⟩
  have same := (finish_iff.mp finish_).1
  have wf : WellFounded (Dependency e) := c.accepts.mp (same.symm ▸ finish_)
  exact ⟨(index_model read).legal,wf,idx,xs,last,final_,read,c,c.perm nd wf,same⟩

/-- The production pass accepts precisely the declarations whose leaves
    are valid and whose aggregate dependencies are well-founded. -/
theorem values_iff (nd : Distinct e) :
    (∃ ls, layoutValues e = .ok ls) ↔ Admissible e ∧ WellFounded (Dependency e) := by
  exact ⟨fun ⟨_,ok⟩ => ⟨(ordered ok nd).legal,(ordered ok nd).finite⟩,fun ⟨legal,wf⟩ => constructed legal nd wf⟩

end ViveProofs.Surface.Layout.Order
