-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Registry

/-! Each projected storage action comes from a written call in the
same destructor position, with both of its layout arguments and
the expected object allocation table. -/
namespace Vive.C.Resources.Aligned

private theorem mapped {xs ys : List Action} (got : xs.mapM (project p) = some ys) (member : y ∈ ys) :
    ∃ x ∈ xs, project p x = some y := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj got; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at got
    obtain ⟨b,head,more⟩ := Option.bind_eq_some.mp got
    obtain ⟨bs,tail,eq⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj eq
    rcases List.mem_cons.mp member with rfl | next_
    · exact ⟨a,by simp,head⟩
    · obtain ⟨x,m,h⟩ := ih tail next_
      exact ⟨x,List.Mem.tail a m,h⟩

theorem location (issued : (f,k) ∈ (select (Resources.read texts) p).functions) (op : Action)
    (member : op ∈ f.body) (storage : storageAction op) :
    ∃ ts raw e rest, Location.get? texts k = some ts ∧ Issued texts ts ∧
      ts = f.header ++ rest ∧ Destructors.Sequence action rest raw [.symbol "}"] ∧
      Action.object e ∈ raw ∧ e.profile = p ∧ op = e.traversal := by
  obtain ⟨source,found,same,lifted⟩ := selected issued
  obtain ⟨term,part,projected⟩ := mapped lifted member
  obtain ⟨entry,rfl,profile,eq⟩ := object projected storage
  obtain ⟨ts,loc,actual,rest,form,steps⟩ := function_issued found
  have equal : f.header = source.header := by rw [same]; rfl
  exact ⟨ts,source.body,entry,rest,loc,actual,by rw [equal,form],steps,part,profile,eq⟩

end Vive.C.Resources.Aligned
