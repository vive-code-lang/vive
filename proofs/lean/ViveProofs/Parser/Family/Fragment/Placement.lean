-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment

/-! Block placement is a permutation of the numbered rows after
    removing the template's hole. A nested request cannot copy or
    discard any piece of the block it receives. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame.FamilyFragment.Body (arrange Piece Placement nest attached)
open Vive.Surface.Frame.FamilyBody (padding)
open Lean.Order
open scoped Vive.Analysis.ResultOrder

def ordinals : List Piece → List Nat
  | [] => []
  | .line _ i _ :: tail => i :: ordinals tail
  | .call _ pre none :: tail => ordinals pre ++ ordinals tail
  | .call _ pre (some (_,post)) :: tail => ordinals pre ++ ordinals post ++ ordinals tail
termination_by xs => sizeOf xs

private theorem append (xs ys : List Piece) : ordinals (xs++ys) = ordinals xs ++ ordinals ys := by
  induction xs with
  | nil => simp [ordinals]
  | cons x _ ih =>
    cases x with
    | line => simp [ordinals,ih]
    | call _ _ post =>
      rcases post with _ | ⟨col,rs⟩ <;> simp [ordinals,ih]

private theorem span (p : α → Bool) (xs acc : List α) :
    (List.span.loop p xs acc).1 ++ (List.span.loop p xs acc).2 = acc.reverse ++ xs := by
  induction xs generalizing acc with
  | nil => simp [List.span.loop]
  | cons x xs ih =>
    rw [List.span.loop]
    cases p x <;> simp [ih]

def positions (xs : Array (Placement n)) := xs.toList.map (fun p => p.index.val)

private def indexes (xs : List Vive.Surface.Frame.FamilyFragment.Body.Item) := ordinals (xs.map Prod.fst)

private theorem push (pre body post rest : List Nat) :
    (pre++body++post++rest).Perm (pre++post++body++rest) := by
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁:=body) (l₂:=post)).append_left pre |>.append_right rest

private theorem arranged (path : String) (n : Nat) :
    ∀ stack out result, arrange path n stack out = .ok result →
      (positions result).Perm (positions out ++ indexes stack) := by
  let valid := fun stack out (res : Except String (Array (Placement n))) =>
    ∀ result, res = .ok result → (positions result).Perm (positions (n:=n) out ++ indexes stack)
  apply Vive.Surface.Frame.FamilyFragment.Body.arrange.fixpoint_induct path n (fun f => ∀ stack out, valid stack out (f stack out))
    (admissible_pi_apply (fun stack (f : Array (Placement n) → Except String (Array (Placement n))) => ∀ out, valid stack out (f out))
      (fun stack => admissible_pi_apply (valid stack) (by intro _; apply admissible_flatOrder; intro _ h; cases h)))
  intro f ih stack out result hit
  cases stack with
  | nil => cases hit; simp [indexes,ordinals]
  | cons pair tail =>
    obtain ⟨entry,d⟩ := pair
    cases entry with
    | line r i note =>
      dsimp only at hit
      split at hit
      · simpa [positions,indexes,ordinals] using ih _ _ _ hit
      · cases hit
    | call site pre post =>
      cases post with
      | none =>
        have k := ih _ _ _ hit
        simpa [indexes,nest,Function.comp_def,append,ordinals] using k
      | some args =>
        obtain ⟨col,post⟩ := args
        let live := attached (padding site.text + d)
        dsimp only at hit
        split at hit
        · cases hit
        generalize found : tail.span live = cut at hit
        obtain ⟨body,rest⟩ := cut
        have eq : body ++ rest = tail := by
          have both := span live tail []
          unfold List.span at found
          simpa [found] using both
        dsimp only at hit
        split at hit
        · split at hit
          · cases hit
          · have k := ih _ _ _ hit
            have sh := push (positions out ++ ordinals pre) (indexes body) (ordinals post) (indexes rest)
            apply k.trans
            simp [indexes,nest,Function.comp_def,append,ordinals,←eq] at sh ⊢
            exact sh
        · cases hit

open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyFragment.Body (closes continues closeAfterBody)

def retained (rs : Array ExpandedRow) (p : Placement rs.size) := !closes rs[p.index]

/-- Scope restoration can move only generated rows. Every placement and
    its shift is preserved, and all other placements keep their order. -/
theorem close_preserves (rs : Array ExpandedRow) (order : Array (Placement rs.size)) :
    (closeAfterBody rs order).toList.Perm order.toList ∧
    (closeAfterBody rs order).toList.filter (retained rs) = order.toList.filter (retained rs) := by
  let result (xs : List (Placement rs.size)) (rows ends : Array (Placement rs.size)) :=
    let (ys,zs) := xs.foldl (closeAfterBody.next rs) (rows,ends)
    (ys ++ zs).toList
  have aux (xs : List (Placement rs.size)) (rows ends : Array (Placement rs.size))
      (hidden : ends.toList.filter (retained rs) = []) :
      (result xs rows ends).Perm (rows.toList ++ ends.toList ++ xs) ∧
      (result xs rows ends).filter (retained rs) = (rows.toList ++ xs).filter (retained rs) := by
    induction xs generalizing rows ends with
    | nil => simp [result,hidden]
    | cons p xs ih =>
      by_cases end_ : closes rs[p.index.val]
      · have drop : retained rs p = false := by simp [retained,end_]
        have := ih rows (ends.push p) (by simp [drop,hidden])
        simpa [result,closeAfterBody.next,end_,drop,List.append_assoc] using this
      by_cases body : continues rs[p.index.val]
      · obtain ⟨all,kept⟩ := ih (rows.push p) ends hidden
        have swap := List.Perm.append_left rows.toList (List.perm_middle (a:=p) (l₁:=ends.toList) (l₂:=xs)).symm
        constructor
        · simp only [Array.push_toList,List.append_assoc,List.singleton_append] at all
          simpa [result,closeAfterBody.next,end_,body,List.append_assoc] using all.trans swap
        · simpa [result,closeAfterBody.next,end_,body,List.append_assoc] using kept
      · have := ih ((rows ++ ends).push p) #[] rfl
        simpa [result,closeAfterBody.next,end_,body,hidden,List.append_assoc] using this
  have h := aux order.toList #[] #[] rfl
  simpa [result,Array.foldl_toList,closeAfterBody] using h

open Vive.Surface.Frame.FamilyFragment.Body (place render followed)

/-- No block holes were selected. Generated rows may slide to the end
    of a supplied body, but every other leaf is physically unchanged. -/
theorem unspliced (ok : place path rs none = .ok order) :
    (render rs order).toList.Perm rs.toList ∧
    (render rs order).toList.filter (!closes ·) = rs.toList.filter (!closes ·) := by
  cases test : followed rs
  · simp [place,test,bind,Except.bind,pure,Except.pure] at ok
    subst order; simp [render]
  · simp [place,test,bind,Except.bind,pure,Except.pure] at ok
    subst order
    let original := Array.ofFn fun i : Fin rs.size => (⟨i,0⟩ : Placement rs.size)
    have complete : original.toList.map (Placement.read rs) = rs.toList := by
      rw [←Array.toList_map]
      apply congrArg Array.toList
      apply Array.ext (by simp [original])
      intro i h k
      simp [original,Placement.read]
    obtain ⟨all,kept⟩ := close_preserves rs original
    have filtered (xs : List (Placement rs.size)) (perm : xs.Perm original.toList) :
        (xs.map (Placement.read rs)).filter (!closes ·) =
          (xs.filter (retained rs)).map (Placement.read rs) := by
      rw [List.filter_map]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro p hp
      obtain ⟨i,rfl⟩ : ∃ i : Fin rs.size, (⟨i,0⟩ : Placement rs.size) = p := by
        simpa [original,Array.toList_ofFn] using perm.mem_iff.mp hp
      simp [Placement.read,retained]
    simp only [render,Array.toList_map]
    constructor
    · simpa only [complete] using all.map (Placement.read rs)
    · rw [←complete,filtered _ all,filtered _ (List.Perm.refl _),kept]

open Vive.Core.Result (bind_ok)

theorem placed (ok : place path rs (some tree) = .ok order) :
    ∃ items, order = some items ∧ (positions items).Perm (ordinals tree.toList) := by
  obtain ⟨items,run,eq⟩ := bind_ok ok
  have covered : (positions items).Perm (ordinals tree.toList) := by
    simpa [positions,indexes,nest,Function.comp_def] using arranged _ _ _ _ _ run
  refine ⟨_,Except.ok.inj eq.symm,?_⟩
  split
  · exact ((close_preserves rs items).1.map _).trans covered
  · exact covered

end ViveProofs.Parser.Family.Fragment
