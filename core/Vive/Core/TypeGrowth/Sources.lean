-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Rank
import Vive.Core.TypeGrowth.Parameters

/-! Every variable in a supplied type argument contributes a graph
    constraint to the corresponding parameter of the callee. -/
namespace Vive.Core.TypeGrowth

def Supplies (es : List Edge) (caller callee : String) (params : List String) (ts : List Ty) :=
  arcs caller callee params ts ⊆ es

theorem supplies (prior caller callee params ts) : Supplies (add prior caller callee params ts) caller callee params ts := by
  intro e m; rw [add_eq]; exact List.mem_append_left _ (List.mem_reverse.mpr m)

theorem retains (prior caller callee params ts) : prior ⊆ add prior caller callee params ts := by
  intro e m; rw [add_eq]; exact List.mem_append_right _ m

theorem nested (t : Ty) : ∀ v ∈ variables t true, v.2 = true := by
  rintro ⟨n,g⟩ h
  exact ((variable_iff t true).mp h).2

theorem under (other : ¬∃ n, t = .var n) (mem : (name,grow) ∈ variables t) : grow = true := by
  rw [((variable_iff t false).mp mem).2,Bool.false_or]
  exact bne_iff_ne.mpr (fun h => other ⟨_,h⟩)

def Constrained (r : Vertex → Nat) (caller callee param : String) (t : Ty) :=
  ∀ n g, (n,g) ∈ variables t → Supports r (link caller callee param (n,g))

theorem constrained (ok : check es = .ok ()) (h : Supplies es caller callee params args) (m : (t,n) ∈ args.zip params) :
    Constrained (rank es) caller callee n t := fun _ _ v => supports ok (h (emits m v))

end Vive.Core.TypeGrowth
