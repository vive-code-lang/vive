-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

abbrev PolicyCall (p : Checked) := Target p × Bool

def needs (g : Shared.Layout p q) : PolicyCall p := (g.cmp,g.fallible)

def Layout.calls (g : Layout p q) : List (PolicyCall p) :=
  [needs g.scan.worker,needs g.combine.worker,needs g.planner.merge.worker,
   needs g.joining.child_.view_,needs g.joining.search.child_.view_,
   needs g.bottomUp.splice.child_.view_,needs g.bottomUp.splice.search.child_.view_]

def Policies (g : Layout p q) (w : Window) := ∀ call ∈ g.calls, Exact p call.1.proc w call.2

theorem Policies.enough {g : Layout p q} (h : Policies g w) : Comparisons g w := by
  have fit {r} (c : Shared.Layout p r) (member : needs c ∈ g.calls) : Exact p c.cmp.proc w c.fallible := h (needs c) member
  have via {r} (c : Shared.Layout p r) (member : needs c ∈ g.calls) : Compares Window.sharedArgs p r w :=
    shared c (fit c member)
  have member {r} (c : Child.Layout p r) (member : needs c.view_ ∈ g.calls) : Compares Window.cmpArgs p r w :=
    child c (fit c.view_ member)
  refine ⟨via g.scan.worker ?_,via g.combine.worker ?_,via g.planner.merge.worker ?_,
    ⟨member g.joining.child_ ?_,member g.joining.search.child_ ?_⟩,
    ⟨member g.bottomUp.splice.child_ ?_,member g.bottomUp.splice.search.child_ ?_⟩⟩
  all_goals simp only [Layout.calls,List.mem_cons,true_or,or_true]

end Sorting

end ViveProofs.Libraries.Resident.Stable
