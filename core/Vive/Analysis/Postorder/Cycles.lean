-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Closure

namespace Vive.Analysis.Postorder
open Reachable (Reach)
variable {α : Type} {next : α → Except String (List α)}

def Edge (next : α → Except String (List α)) (x y : α) := ∃ ts, next x = .ok ts ∧ y ∈ ts

/-- Nonempty paths distinguish a cycle from the starting vertex. -/
inductive Path (next : α → Except String (List α)) (x : α) : α → Prop where
  | edge (h : Edge next x y) : Path next x y
  | step (before : Path next x y) (h : Edge next y z) : Path next x z

private theorem unequal {r : α → α → Prop} (acc : Acc r x) (back : r x x) : False := by
  induction acc with | intro x _ ih => exact ih x back back

theorem acyclic (a : Acc (fun child parent => Edge next parent child) x) (back : Path next x x) : False := by
  have reachable : Acc (fun y x => Path next x y) x := by
    clear back
    induction a with
    | intro x _ ih =>
      refine .intro _ ?_
      intro y h
      induction h with
      | edge e => exact ih _ e
      | step _ e h => exact h.inv (.edge e)
  exact unequal reachable back

def Cycle (roots : List α) (next : α → Except String (List α)) :=
  ∃ x, Reach roots next x ∧ Path next x x

private theorem Visit.cyclic (v : Visit next path todo done c out d)
    (before : c → Cycle roots next) (reached : ∀ y ∈ todo, Reach roots next y)
    (ancestors : ∀ a ∈ path, ∀ y ∈ todo, Path next a y) : d → Cycle roots next := by
  induction v with
  | finish => exact before
  | reuse _ _ ih =>
    exact ih before (fun _ h => reached _ (List.mem_cons_of_mem _ h))
      (fun a h y m => ancestors a h y (List.mem_cons_of_mem _ m))
  | cycle _ mem _ ih =>
    exact ih (fun _ => ⟨_,reached _ List.mem_cons_self,ancestors _ mem _ List.mem_cons_self⟩)
      (fun _ h => reached _ (List.mem_cons_of_mem _ h)) (fun a h y m => ancestors a h y (List.mem_cons_of_mem _ m))
  | expand _ _ lookup _ _ below later =>
    have sub := below before (fun _ m => .step (reached _ List.mem_cons_self) lookup m) (by
      intro a ha y m
      rcases List.mem_cons.mp ha with rfl|other
      · exact .edge ⟨_,lookup,m⟩
      · exact .step (ancestors a other _ List.mem_cons_self) ⟨_,lookup,m⟩)
    exact later sub (fun _ h => reached _ (List.mem_cons_of_mem _ h))
      (fun a h y m => ancestors a h y (List.mem_cons_of_mem _ m))

private theorem Visit.unmarked (v : Visit next path todo done c out d) (clear : d = false) :
    c = false ∧ todo ⊆ out := by
  induction v with
  | finish => exact ⟨clear,by simp⟩
  | reuse known tail ih =>
    obtain ⟨clean,rest⟩ := ih clear
    exact ⟨clean,List.cons_subset.mpr ⟨tail.keeps known,rest⟩⟩
  | cycle _ _ _ ih => cases (ih clear).1
  | expand _ _ _ _ tail below later =>
    obtain ⟨clean,rest⟩ := later clear
    exact ⟨(below clean).1,List.cons_subset.mpr ⟨tail.keeps (by simp),rest⟩⟩

theorem Closed.contains (closed : Closed next xs) (hx : x ∈ xs) (edge : Edge next x y) : y ∈ xs := by
  obtain ⟨ts,lookup,mem⟩ := edge
  obtain ⟨_,found,keep⟩ := closed x hx
  cases Except.ok.inj (lookup.symm.trans found)
  exact keep mem

variable [BEq α]

/-- Every immediate dependency has a smaller declaration index than its user. -/
def Ordered (next : α → Except String (List α)) (xs : List α) :=
  ∀ x ∈ xs, ∀ y, Edge next x y → xs.idxOf y < xs.idxOf x

theorem Ordered.descends (order : Ordered next xs) (closed : Closed next xs) (hx : x ∈ xs) (path : Path next x y) :
    y ∈ xs ∧ xs.idxOf y < xs.idxOf x := by
  induction path with
  | edge h => exact ⟨closed.contains hx h,order _ hx _ h⟩
  | step _ h ih => exact ⟨closed.contains ih.1 h,Nat.lt_trans (order _ ih.1 _ h) ih.2⟩

variable [LawfulBEq α]

private theorem Ordered.push (o : Ordered next xs) (new_ : t ∉ xs) (ready : ∀ y, Edge next t y → y ∈ xs) :
    Ordered next (xs++[t]) := by
  intro x hx y edge
  rcases List.mem_append.mp hx with hx|hx
  · have earlier := o x hx y edge
    have bound := List.idxOf_lt_length hx
    have mem : y ∈ xs := by
      by_cases absent : y ∈ xs
      · exact absent
      rw [List.idxOf_eq_length absent] at earlier
      omega
    simpa [List.idxOf_append,hx,mem] using earlier
  · cases List.mem_singleton.mp hx
    have mem := ready y edge
    simpa [List.idxOf_append,mem,new_] using List.idxOf_lt_length mem

private theorem Visit.order (v : Visit next path todo done c out d) (before : Ordered next done)
    (clear : d = false) : Ordered next out := by
  induction v with
  | finish => exact before
  | reuse _ _ ih => exact ih before clear
  | cycle _ _ tail _ => cases (tail.unmarked clear).1
  | expand fresh _ lookup tree tail below later =>
    have empty := (tail.unmarked clear).1
    have sub := below before empty
    apply later _ clear
    refine sub.push (tree.avoids List.mem_cons_self fresh) ?_
    rintro y ⟨_,same,m⟩
    cases Except.ok.inj (lookup.symm.trans same)
    exact (tree.unmarked empty).2 m

variable [Hashable α]

theorem cycle_iff (ran : ofRoots roots next = .ok (out,d)) : d ↔ Cycle roots next := by
  have v := ofRoots_visit ran
  refine ⟨v.cyclic (by simp) (fun _ h => .root h) (by simp),?_⟩
  rintro ⟨x,reachable,loop⟩
  cases d
  · have o := v.order (by simp [Ordered]) rfl
    obtain ⟨_,mem,closed⟩ := v.result
    exact False.elim (Nat.lt_irrefl _ (o.descends closed ((mem x).mpr reachable) loop).2)
  · rfl

theorem ordered_iff (ran : ofRoots roots next = .ok (out,d)) : Ordered next out ↔ d = false := by
  refine ⟨?_,(ofRoots_visit ran).order (by simp [Ordered])⟩
  intro order
  apply Bool.eq_false_iff.mpr
  intro flag
  obtain ⟨x,reach,loop⟩ := (cycle_iff ran).mp flag
  obtain ⟨_,mem,closed⟩ := inventory ran
  exact Nat.lt_irrefl _ (order.descends closed ((mem x).mpr reach) loop).2

end Vive.Analysis.Postorder
