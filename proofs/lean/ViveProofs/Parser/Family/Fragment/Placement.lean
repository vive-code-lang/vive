-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Blocks

/-! Block placement is a permutation of the numbered rows after
    removing the template's hole. A nested request cannot copy or
    discard any piece of the block it receives. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame.FamilyFragment.Body (arrange Piece Placement nest depth)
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
        let live := fun (x : Vive.Surface.Frame.FamilyFragment.Body.Item) => !x.1.content || depth x > padding site.text + d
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

open Vive.Surface.Frame.FamilyFragment.Body (place)
open Vive.Core.Result (bind_ok)

theorem placed (ok : place path rs (some tree) = .ok order) :
    ∃ items, order = some items ∧ (positions items).Perm (ordinals tree.toList) := by
  obtain ⟨items,run,eq⟩ := bind_ok ok
  refine ⟨items,Except.ok.inj eq.symm,?_⟩
  simpa [positions,indexes,nest,Function.comp_def] using arranged _ _ _ _ _ run

end ViveProofs.Parser.Family.Fragment
