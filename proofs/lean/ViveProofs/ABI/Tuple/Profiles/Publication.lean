-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Tuple

/-! Public results observed at all finite C execution budgets. A
    profile may change the number of blocks per iteration. The
    entire publication, including the caller store, is compared. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar

abbrev Invocation := Nat → TupleResult

structure Agreement (hot cold : Invocation) : Prop where
  returns : ∀ {flag fields store}, (∃ n, hot n = .returned flag fields store) ↔ ∃ k, cold k = .returned flag fields store
  safe : (∀ n, cold n ≠ .undefined) → ∀ n, hot n ≠ .undefined

theorem Agreement.refl : Agreement f f := ⟨Iff.rfl,id⟩
theorem Agreement.trans (a : Agreement f g) (b : Agreement g h) : Agreement f h :=
  ⟨a.returns.trans b.returns,fun s => a.safe (b.safe s)⟩

abbrev Machine := Nat → Program.State

structure Relation (cut : Store → Store) (hot cold : Machine) : Prop where
  returns : ∀ {flag store}, (∃ k, cold k = .returned flag store) ↔
    ∃ h, cut h = store ∧ ∃ n, hot n = .returned flag h
  safe : (∀ n, cold n ≠ .undefined) → ∀ n, hot n ≠ .undefined

variable {a : TupleAdapter} {cold hot : Machine}

def showResult (a : TupleAdapter) (dst : Destinations) (caller : Store) (f : Machine) (n : Nat) :=
  a.finish dst caller (f n).view

private theorem completed (done : showResult a dst caller f n = .returned ok fields store) :
    ∃ b s, f n = .returned b s := by
  unfold showResult at done
  cases h : f n <;> rw [h] at done
  case running | undefined => cases done
  case returned => exact ⟨_,_,rfl⟩

private theorem publishes (rel : Relation cut hot cold) (equal : ∀ s, a.fields (cut s) = a.fields s) :
    Agreement (showResult a dst caller hot) (showResult a dst caller cold) := by
  have finish (b : Bool) (s : Store) : a.finish dst caller (.returned b (cut s)) = a.finish dst caller (.returned b s) := by
    cases b <;> simp only [TupleAdapter.finish,equal]
  have transfer (n b s) (result : hot n = .returned b s) : ∃ k, showResult a dst caller cold k = showResult a dst caller hot n := by
    obtain ⟨k,run_⟩ := rel.returns.mpr ⟨s,rfl,n,result⟩
    exact ⟨k,by rw [showResult,showResult,run_,result]; exact finish b s⟩
  constructor
  · intro ok fields store
    constructor
    · rintro ⟨n,h⟩
      obtain ⟨b,s,result⟩ := completed h
      obtain ⟨k,eq⟩ := transfer n b s result
      exact ⟨k,eq.trans h⟩
    · rintro ⟨k,h⟩
      obtain ⟨b,s,result⟩ := completed h
      obtain ⟨u,rfl,n,hit⟩ := rel.returns.mp ⟨k,result⟩
      refine ⟨n,?_⟩
      rw [showResult,hit]
      rw [showResult,result] at h
      exact (finish b u).symm.trans h
  · intro ok n bad
    cases hit : hot n with
    | running => rw [showResult,hit] at bad; cases bad
    | undefined =>
      apply rel.safe _ n hit
      intro k h
      apply ok k
      rw [showResult,h]; rfl
    | returned b s =>
      obtain ⟨k,eq⟩ := transfer _ _ _ hit
      exact ok k (eq.trans bad)

def machine (defs : List String) (w : Worker) (xs : List Int) (r : Worker.Resolver) (n : Nat) :=
  Program.run defs n (.running w ⟨w.entry,w.storage xs⟩ []) .specified r

theorem invoke (h : a.Calls first) (c : a.Calls second)
    (rel : Relation cut (machine hs first xs hf) (machine cs second xs cf)) (same : ∀ s, a.fields (cut s) = a.fields s) :
    Agreement (fun n => a.invoke first xs dst caller n hs hf) (fun n => a.invoke second xs dst caller n cs cf) := by
  unfold TupleAdapter.invoke TupleAdapter.start
  simp only [if_pos h,if_pos c]
  cases admitted (a.lookup xs) a.checks with
  | none => exact .refl
  | some pass =>
    cases pass
    · exact .refl
    by_cases allow : a.ranges.all (·.passes dst) = true
    · simp only [if_pos allow,Renderer.Shared.Tuple.work_eq h,Renderer.Shared.Tuple.work_eq c]
      exact publishes rel same
    · simp only [if_neg allow]
      exact .refl

end ViveProofs.ABI.Tuple.Profiles
