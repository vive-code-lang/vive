-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Postorder.Bounds
import Vive.Core.CLayout.Finite
import Vive.Core.Check.Growth

/-! The two dependency walks used by native layout preparation, including missing types and inline cycles. -/
namespace ViveProofs.Cost.Postorder

open Vive.Analysis.Postorder

open Vive.Core Native
open Worklist (weight degree)

private def finish (p : Checked) : Outcome Ty → Result Layout
  | .error e => .error e
  | .ok (_,true) => .error "recursive inline native layout"
  | .ok (ts,false) => .ok (Layout.fromTypes p ts true)

/-- The second traversal orders inline declarations only when
    the first traversal finds a recursive dependency. -/
inductive Assembly (p : Checked) (roots : List Ty) : Work Ty → Work Ty → Result Layout → Prop
  | refused (run : Read roots (typeDependencies p) (.error why) w) : Assembly p roots w {} (.error why)
  | first (run : Read roots (typeDependencies p) (.ok (ts,false)) w) : Assembly p roots w {} (.ok (Layout.fromTypes p ts false))
  | second (run : Read roots (typeDependencies p) (.ok (ts,true)) w)
      (sorted : Read ts (declarationDependencies p) status next_) : Assembly p roots w next_ (finish p status)

theorem Assembly.result (r : Assembly p roots a b out) : Layout.make p roots = out := by
  simp only [Layout.make]
  cases r with
  | refused run | first run => rw [run.result]; rfl
  | @second _ _ status _ scan tail =>
    simp only [scan.result,bind,Except.bind,if_true,tail.result]
    cases status
    · rfl
    rename_i result
    obtain ⟨_,flag⟩ := result
    cases flag <;> rfl

private theorem declaration (ok : declarationDependencies p t = .ok ts) (h : y ∈ ts) : Layout.Child p.records t y := by
  unfold declarationDependencies at ok
  split at ok
  · cases ok; contradiction
  split at ok <;> first | exact (Layout.child ok).mp h | cases ok; contradiction

private theorem counts (p : Checked) (xs : List Ty) :
    weight (degree (declarationDependencies p)) xs ≤ weight (degree (typeDependencies p)) xs := by
  have one (t : Ty) : degree (declarationDependencies p) t ≤ degree (typeDependencies p) t := by
    change ((declarationDependencies p t).toOption.getD []).length ≤ _
    unfold declarationDependencies
    split
    · exact Nat.zero_le _
    split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  induction xs with
  | nil => simp
  | cons k xs ih => exact Nat.add_le_add (one k) ih

structure LayoutBudget (roots types : List Ty) (edges : Nat) (a b : Work Ty) : Prop where
  first : a.reads.Nodup ∧ a.reads ⊆ types
  second : b.reads.Nodup ∧ b.reads ⊆ types
  reads : a.reads.length + b.reads.length ≤ 2*types.length
  scans : a.pops + b.pops ≤ roots.length + types.length + 2*edges
  emits : a.emits + b.emits ≤ 2*types.length
  depth : max a.depth b.depth ≤ types.length

private theorem single (bound : Budget roots (typeDependencies p) types w) :
    LayoutBudget roots types (weight (degree (typeDependencies p)) types) w {} := by
  have ⟨un,inside,reads,pops,emits,depth,_⟩ := bound
  exact ⟨⟨un,inside⟩,⟨by simp,by simp⟩,by simp; omega,by simp; omega,by simp; omega,by simpa⟩

private theorem layout (p : Checked) (roots types : List Ty) (covers : ∀ x, x ∈ types ↔ Layout.Required p.records roots x) :
    ∃ a b, Assembly p roots a b (Layout.make p roots) ∧
      LayoutBudget roots types (weight (degree (typeDependencies p)) types) a b := by
  have support : Covered roots (typeDependencies p) types :=
    ⟨fun t m=>(covers t).mpr (.root m),fun x m _ ok y hy=>(covers _).mpr (.child ((covers _).mp m) ((Layout.child ok).mp hy))⟩
  obtain ⟨w,read_,bound⟩ := bounded support
  cases h : ofRoots roots (typeDependencies p) <;> rw [h] at read_
  · have result := Assembly.refused read_
    exact ⟨_,_,result.result.symm ▸ result,single bound⟩
  rename_i pair
  obtain ⟨ts,c⟩ := pair
  cases c
  · have result := Assembly.first read_
    exact ⟨_,_,result.result.symm ▸ result,single bound⟩
  have sub : ts ⊆ types := by
    intro y m
    have reach := ((inventory h).2.1 _).mp m
    clear m
    induction reach with
    | root first => exact support.1 first
    | step _ next_ hi ih => exact support.2 _ ih _ next_ hi
  have covered : Covered ts (declarationDependencies p) types :=
    ⟨sub,fun x old _ ok y m=>(covers _).mpr (.child ((covers x).mp old) (declaration ok m))⟩
  obtain ⟨v,saw,budget⟩ := bounded covered
  have closed := read_.complete rfl
  have ne : ts.length = w.emits := by simpa using closed.size
  have ⟨un,inside,reads,pops,emits,depth,_⟩ := bound
  have ⟨un2,in2,n2,p2,e2,d2,_⟩ := budget
  have edges := counts p types
  have result := Assembly.second read_ saw
  exact ⟨_,_,result.result.symm ▸ result,⟨un,inside⟩,⟨un2,in2⟩,by omega,by omega,by omega,by omega⟩

def LayoutWork (p : Checked) (roots : List Ty) :=
  ∃ types, types.Nodup ∧ (∀ t, t ∈ types ↔ Layout.Required p.records roots t) ∧
    ∃ first second, Assembly p roots first second (Layout.make p roots) ∧
      LayoutBudget roots types (weight (degree (typeDependencies p)) types) first second

theorem layouts (ok : Typing.Nominals.Admitted p.records) (roots : List Ty) : LayoutWork p roots := by
  obtain ⟨ts,finite⟩ := Layout.finite_required ok roots
  let types := (Std.HashSet.ofList ts).toList
  have eq_ : ∀ t, t ∈ types ↔ Layout.Required p.records roots t := by
    intro t
    simpa [types,Std.HashSet.mem_iff_contains] using finite t
  have nd : types.Nodup := by simpa only [List.Nodup,beq_eq_false_iff_ne] using (Std.HashSet.ofList ts).distinct_toList
  exact ⟨types,nd,eq_,layout p roots types eq_⟩

theorem admitted (ok : check src = .ok p) (roots : List Ty) : LayoutWork p roots := layouts (check_nominals ok) roots

end ViveProofs.Cost.Postorder
