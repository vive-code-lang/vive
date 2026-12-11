-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable

/-! Relate short-circuit and collecting traversals to ordered reachability. -/
namespace Vive.Analysis.Reachable

variable {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α]

theorem allFromRoots_eq (roots : List α) (callees : α → Except String (List α)) (accepts : α → Bool) :
    allFromRoots roots callees accepts = (reachableFromRoots roots callees).toOption.any (·.all accepts) := by
  let next x := if accepts x then callees x else .error ""
  let fold := foldFromRoots roots id next (fun _ _ => ()) ()
  change fold.isOk = _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    cases seen : fold with
    | error => simp [seen,Except.isOk,Except.toBool] at h
    | ok out =>
      obtain ⟨xs,ran,_⟩ := foldFromRoots_order seen
      have accepted : ∀ x ∈ xs, accepts x := by
        intro x member
        obtain ⟨_,step,_⟩ := (reachableFromRoots_exact ran).2.2 x member
        by_cases good : accepts x = true
        · exact good
        · simp [next,good] at step
      have same := reachableFromRoots_transport (next := callees) ran fun x hit _ step =>
        by simpa [next,accepted x hit] using step
      simp only [same,Except.toOption,Option.any_some,List.all_eq_true]
      exact accepted
  · intro all
    cases seen : reachableFromRoots roots callees with
    | error => simp [seen,Except.toOption] at all
    | ok xs =>
      simp only [seen,Except.toOption,Option.any_some,List.all_eq_true] at all
      have same := reachableFromRoots_transport (next := next ∘ id) seen fun x hit _ step =>
        by simpa [next,all x hit] using step
      obtain ⟨out,ran,_⟩ := foldFromRoots_of_order (add := fun _ _ => ()) (start := ()) same
      rw [show fold = .ok out from ran]
      rfl

theorem allFromRoots_at {roots : List α} {callees : α → Except String (List α)}
    (ok : allFromRoots roots callees accepts) (visit : Reach roots callees x) : accepts x := by
  rw [allFromRoots_eq] at ok
  cases ran : reachableFromRoots roots callees <;> simp only [ran,Except.toOption,Option.any_none,
    Bool.false_eq_true,Option.any_some,List.all_eq_true] at ok
  exact ok _ (((reachableFromRoots_exact ran).2.1 _).mpr visit)

private theorem gathered (xs : List β) (emit : β → List γ) (acc : List γ) :
    (xs.foldl (fun ys x => (emit x).reverseAux ys) acc).reverse = acc.reverse ++ xs.flatMap emit := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [List.reverseAux_eq]

theorem collectFromRoots_ok {roots : List α} {inspect : α → β} {emit : β → List γ}
    {next : β → Except String (List α)} {ys : List γ} :
    collectFromRoots roots inspect next emit = .ok ys ↔
      ∃ xs, reachableFromRoots roots (next ∘ inspect) = .ok xs ∧ ys = xs.flatMap (emit ∘ inspect) := by
  let add := fun (acc : List γ) row => (emit row).reverseAux acc
  have values {out : Collected α (List γ)} {xs} (match_ : out.Matches inspect add [] xs) :
      out.value.reverse = xs.flatMap (emit ∘ inspect) := by
    rw [match_.2]
    dsimp only [add]
    rw [gathered, List.flatMap_map]
    rfl
  change (foldFromRoots roots inspect next add [] >>= fun out => pure out.value.reverse) = _ ↔ _
  constructor
  · intro hit
    cases ran : foldFromRoots roots inspect next add [] <;> simp [ran, bind,Except.bind,pure,Except.pure] at hit
    obtain ⟨xs,order,match_⟩ := foldFromRoots_order ran
    exact ⟨xs,order, hit.symm.trans (values match_)⟩
  · rintro ⟨xs,order,rfl⟩
    obtain ⟨out,ran,match_⟩ := foldFromRoots_of_order (add := add) (start := []) order
    simp only [ran, bind,Except.bind,pure,Except.pure,values match_]

theorem collectFromRoots_toOption (roots : List α) (inspect : α → β) (next : β → Except String (List α))
    (emit : β → List γ) :
    (collectFromRoots roots inspect next emit).toOption =
      (reachableFromRoots roots (next ∘ inspect)).toOption.map (List.flatMap (emit ∘ inspect)) := by
  cases ran : reachableFromRoots roots (next ∘ inspect) with
  | ok xs =>
    rw [collectFromRoots_ok.mpr ⟨_,ran,rfl⟩]; rfl
  | error =>
    cases hit : collectFromRoots roots inspect next emit with
    | error => rfl
    | ok _ =>
      obtain ⟨_,found,_⟩ := collectFromRoots_ok.mp hit
      rw [ran] at found
      contradiction

end Vive.Analysis.Reachable
