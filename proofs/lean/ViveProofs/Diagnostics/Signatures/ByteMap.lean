-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.ByteMap

namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open MapSpec

private theorem load (a : ByteLayout) (v : String) : (loadElement a v).all multiple := by
  cases a <;> rfl

private theorem store (a : ByteLayout) (v : String) : (storeElement a v).all multiple := by
  cases a <;> rfl

private abbrev Block := String × List (List String)

private abbrev Acc := MProd (Array Line) (List (String × Nat))

private def emit (loc : String) (words : List String) : Line := {location := loc,content := .text words}

private def valid (items : List Block) := items.all fun blk => blk.2.all multiple

private def filled (body : Array Line) := body.toList.all fun row => multiple row.words


private theorem walk {xs : List α} {step : α → β → Id (ForInStep β)} (P : β → Prop) (start : P init)
    (each : ∀ x ∈ xs, ∀ v, P v → ControlFlow.Yields P (step x v).run) : P (forIn xs init step).run := by
  induction xs generalizing init with
  | nil => exact start
  | cons x xs ih =>
    have next := each x (by simp) init start
    rw [List.forIn_cons]
    cases h : step x init <;> rw [h] at next
    · contradiction
    · exact ih next (fun a m => each a (List.mem_cons_of_mem _ m))

private theorem write (loc : String) (rows : List (List String)) (safe : rows.all multiple)
    (before : filled start) :
    filled (forIn (m := Id) rows start fun ws body => pure (.yield (body.push (emit loc ws)))).run := by
  refine walk (fun x => filled x) before ?_
  intro x mem body prior
  have row := List.all_eq_true.mp safe x mem
  change filled (body.push (emit loc x))
  simp only [filled,Array.push_toList,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨prior,row⟩

private theorem packed {step : Block → Acc → Id (ForInStep Acc)} {items : List Block}
    (step_ : ∀ label lines a, lines.all multiple → filled a.1 →
      ControlFlow.Yields (fun v : Acc => filled v.1) (step (label,lines) a).run)
    (safe : valid items) : filled (forIn items ⟨#[],[]⟩ step).run.1 := by
  exact walk (fun v : Acc => filled v.1) rfl (by
    rintro ⟨label,lines⟩ mem a
    exact step_ label lines a (List.all_eq_true.mp safe _ mem))

@[simp] private theorem head_tail (a b : String) (xs tail : List String) : multiple (a :: (xs ++ b :: tail)) := by
  cases xs <;> rfl

@[simp] private theorem two (a b : String) (tail : List String) : multiple (a :: b :: tail) := rfl

@[simp] private theorem is_bytes : (MapCapture.bytes == MapCapture.bytes) = true := rfl

@[simp] private theorem word : (MapCapture.word == MapCapture.bytes) = false := rfl

private theorem safe (spec : MapSpec) (name origin loc private_) :
    filled (spec.elaborate name origin loc private_).body := by
  unfold MapSpec.elaborate MapSpec.procedure
  dsimp only [Id.run,pure,bind,Id.instMonad]
  simp only [if_true]
  refine packed ?_ ?_
  · rintro label lines ⟨body,labels⟩ ready before
    dsimp only [Id.run]
    by_cases present : !label.isEmpty <;> simp only [present,↓reduceIte] <;> exact write loc lines ready before
  · cases spec.capture
    case' some c => cases c
    all_goals
      cases spec.inPlace <;> cases spec.reverseInput <;> simp [valid,load,store]

theorem mapped (spec : MapSpec) (name origin loc private_) :
    NoFaultSite (spec.elaborate name origin loc private_) := ordinary (safe ..)

end ViveProofs.Diagnostics.Signatures
