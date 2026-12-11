-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Rank

/-! Every variable in a supplied type argument contributes a graph
    constraint to the corresponding parameter of the callee. -/
namespace Vive.Core.TypeGrowth

def arcs (caller callee : String) (params : List String) (types : List Ty) :=
  (types.zip params).flatMap fun (t,param) => (variables t).map (link caller callee param)

theorem add_eq (initial caller callee params ts) :
    add initial caller callee params ts = (arcs caller callee params ts).reverse ++ initial := by
  induction params generalizing initial ts with
  | nil => simp [add,arcs]
  | cons name ps ih =>
    cases ts with
    | nil => simp [add,arcs]
    | cons ty args =>
      rw [add,ih]
      simp [arcs]

theorem emits (pair : (t,param) ∈ ts.zip params) (v : (name,grow) ∈ variables t) :
    link caller callee param (name,grow) ∈ arcs caller callee params ts :=
  List.mem_flatMap.mpr ⟨_,pair,List.mem_map.mpr ⟨_,v,rfl⟩⟩

def Supplies (es : List Edge) (caller callee : String) (params : List String) (ts : List Ty) :=
  arcs caller callee params ts ⊆ es

theorem supplies (prior caller callee params ts) : Supplies (add prior caller callee params ts) caller callee params ts := by
  intro e m; rw [add_eq]; exact List.mem_append_left _ (List.mem_reverse.mpr m)

theorem retains (prior caller callee params ts) : prior ⊆ add prior caller callee params ts := by
  intro e m; rw [add_eq]; exact List.mem_append_right _ m

theorem nested (t : Ty) : ∀ v ∈ variables t true, v.2 = true := by
  induction t using Ty.rec (motive_2 := fun args => ∀ v ∈ args.flatMap (fun x => variables x true), v.2 = true)
  case cons x xs one rest v h =>
    exact (List.mem_append.mp h).elim (one v) (rest v)
  all_goals simp_all [variables]

theorem under (other : ¬∃ n, t = .var n) (mem : (name,grow) ∈ variables t) : grow = true := by
  have same : variables t false = variables t true := by
    cases t <;> try simp [variables]
    exact (other ⟨_,rfl⟩).elim
  exact nested t _ (same ▸ mem)

def Constrained (r : Vertex → Nat) (caller callee param : String) (t : Ty) :=
  ∀ n g, (n,g) ∈ variables t → Supports r (link caller callee param (n,g))

theorem constrained (ok : check es = .ok ()) (h : Supplies es caller callee params args) (m : (t,n) ∈ args.zip params) :
    Constrained (rank es) caller callee n t := fun _ _ v => supports ok (h (emits m v))

end Vive.Core.TypeGrowth
