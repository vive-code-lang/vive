-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordBounds
import ViveProofs.Packages.Refinements.Values

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference SSA.WordFacts Optimization.WordFacts Optimization.WordFacts.Physical
variable {q : CheckedProc} {ctx : Context} {caps : Thunk (StoredWord.Plan q)} {r : WordContract}

private theorem first (pc : Nat) (args : Array Nat) (guards : List (Nat × Nat)) :
    Refinement.prove q ctx caps contracts pc args {r with guards := (i,tag) :: guards} =
    (match args[i]? with
    | none => pure false
    | some home => do
      let f ← slotAt ctx pc home
      if tag < f.low.toNat || f.high.toNat < tag then return true
      Refinement.prove q ctx caps contracts pc args {r with guards}) := by
  simp only [Refinement.prove,List.forIn_cons,WordContract.contains]
  cases args[i]? with
  | none => rfl
  | some home =>
    simp only [bind_assoc]
    congr 1
    funext f
    split <;> simp

private theorem within (v : Vive.Analysis.Visit (RawStep q policy) initial pc s) (hit : Has s i w) :
    w.toNat ≤ ((caps.get.bound? pc i).getD StoredWord.wordMax) := by
  cases raw : caps.get.bound? pc i with
  | none => exact Nat.le_of_lt_succ w.toNat_lt_size
  | some n => exact caps.get.upper_on_visit (a := .reg i) v raw hit

variable (frame : AtFrame ctx pc s) (src : Sources q contracts pc s)
    (visit : Vive.Analysis.Visit (RawStep q policy) initial pc s) (actual : Supplies s args vs)
include frame src visit actual

private theorem base (r : WordContract) :
    Ensures (Accurate ctx) (fun hit => hit = true → Bounded {r with guards := []} vs)
      (Refinement.prove q ctx caps contracts pc args {r with guards := []}) := by
  simp only [Refinement.prove,List.forIn_nil,pure_bind]
  cases arg : args[r.slot]? with
  | none => exact Ensures.pure_ (fun h => by contradiction)
  | some i =>
    let run := do
      let facts ← slotAt ctx pc i
      if r.contains facts.low.toNat facts.high.toNat then return true
      let hi := min facts.high.toNat ((caps.get.bound? pc i).getD StoredWord.wordMax)
      return r.contains facts.low.toNat hi
    have word : Ensures (Accurate ctx) (fun hit => hit = true → Bounded {r with guards := []} vs) run := by
      apply (slotAt_sound ctx pc i).then_
      intro facts known
      have limits (w) (h : vs r.slot = some w) :=
        known _ (Present.occupies frame (actual.load arg h))
      split
      · rename_i ok
        exact Ensures.pure_ (fun _ _ w h => Fits.of_between ok (limits w h).lower (limits w h).upper)
      · simp only [pure_bind]
        exact Ensures.pure_ (fun ok _ w h => Fits.of_between ok (limits w h).lower
          (Nat.le_min.mpr ⟨(limits w h).upper,within visit (actual.load arg h)⟩))
    dsimp only
    cases src_ : Refinement.sourceRange q contracts pc i with
    | none => exact word
    | some old =>
      dsimp only
      have known (w) (h : vs r.slot = some w) := src i old w src_ (actual.load arg h)
      split
      · rename_i ok
        exact Ensures.pure_ (fun _ _ w h => Fits.of_source (known w h) ok)
      split
      · rename_i ok
        exact Ensures.pure_ (fun _ _ w h => Fits.of_wrapped (known w h) ok)
      exact word

private theorem checked (r : WordContract) (gs : List (Nat × Nat)) (fit : Small gs) :
    Ensures (Accurate ctx) (fun hit => hit = true → Bounded {r with guards := gs} vs)
      (Refinement.prove q ctx caps contracts pc args {r with guards := gs}) := by
  induction gs with
  | nil => exact base frame src visit actual r
  | cons g gs ih =>
    obtain ⟨i,tag⟩ := g
    rw [first]
    cases arg : args[i]? with
    | none => exact Ensures.pure_ (fun h => by contradiction)
    | some home =>
      apply (slotAt_sound ctx pc home).then_
      intro f facts
      split
      · rename_i out
        apply Ensures.pure_
        intro _ active
        have heard := active (i,tag) (.head _)
        have bounds := facts _ (Present.occupies frame (actual.load arg heard))
        have eq := word_roundtrip (fit (i,tag) (.head _))
        have low := UInt64.le_iff_toNat_le.mp bounds.lower
        have high := UInt64.le_iff_toNat_le.mp bounds.upper
        simp only [eq] at low high
        simp only [Bool.or_eq_true,decide_eq_true_eq] at out
        omega
      · simp only [pure_bind]
        intro cache valid
        obtain ⟨acc,ok⟩ := ih (fun _ hit => fit _ (.tail _ hit)) cache valid
        exact ⟨acc,fun yes active => ok yes (fun _ m => active _ (.tail _ m))⟩

/-- A successful query justifies the declared interval of every live
word under the selected constructor and preserves the shared cache. -/
theorem prove (fit : Small r.guards) :
    Ensures (Accurate ctx) (fun hit => hit = true → Bounded r vs)
      (Refinement.prove q ctx caps contracts pc args r) :=
  checked frame src visit actual r r.guards fit

omit frame src visit actual

private theorem preserves_ (r : WordContract) (gs : List (Nat × Nat)) :
    Ensures (Accurate ctx) (fun _ => True) (Refinement.prove q ctx caps contracts pc args {r with guards := gs}) := by
  induction gs with
  | nil =>
    simp only [Refinement.prove,List.forIn_nil,pure_bind]
    repeat' first | exact Ensures.pure_ trivial | apply (slotAt_sound _ _ _).then_; intro _ _ | split
  | cons pair gs ih =>
    obtain ⟨i,tag⟩ := pair
    rw [first]
    cases args[i]? with
    | none => exact Ensures.pure_ trivial
    | some home =>
      apply (slotAt_sound ctx pc home).then_
      intro _ _
      split
      · exact Ensures.pure_ trivial
      · exact ih

theorem preserves (valid : Accurate ctx cache) : Accurate ctx (Refinement.prove q ctx caps contracts pc args r cache).2 :=
  (preserves_ (q := q) (caps := caps) (contracts := contracts) (pc := pc) (args := args) r r.guards cache valid).1

end ViveProofs.Packages.Refinements
