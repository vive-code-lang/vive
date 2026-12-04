-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Split

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference Optimization.WordFacts Optimization.WordFacts.Physical
open Refinement (Contracts bounds sourceRange)
variable {q : CheckedProc} {rules : Contracts} {pc : Nat}

private theorem source_is_listed (hit : sourceRange q rules pc i = some r) : ∃ name edge, Listed rules name edge r := by
  obtain ⟨v,_,get⟩ := Option.bind_eq_some.mp hit
  dsimp only at get
  split at get
  · exact ⟨_,_,(specified get).1⟩
  · obtain ⟨_,_,res⟩ := Option.bind_eq_some.mp get
    split at res <;> try contradiction
    obtain ⟨_,_,val⟩ := Option.bind_eq_some.mp res
    exact ⟨_,_,(specified val).1⟩
  · contradiction

private theorem allWords (x : UInt64) : 0 ≤ x ∧ x ≤ UInt64.ofNat StoredWord.wordMax :=
  ⟨UInt64.zero_le,UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt_size)⟩

theorem Sources.bounds (src : Sources q rules pc s) (proper_ : Proper rules) (read_ : readArg s a = .ok x) :
    (Refinement.bounds q rules pc a).1 ≤ x ∧ x ≤ (Refinement.bounds q rules pc a).2 := by
  cases a with
  | lit n => cases read_; exact ⟨UInt64.le_refl _,UInt64.le_refl _⟩
  | reg i =>
    simp only [Refinement.bounds]
    cases hit : sourceRange q rules pc i with
    | none => exact allWords x
    | some r =>
      by_cases roll : r.wraps
      · simpa [roll] using allWords x
      have sat := src _ _ _ hit read_
      obtain ⟨name,edge,found⟩ := source_is_listed hit
      obtain ⟨lo,hi⟩ := (proper_ name edge _ found).2
      simp only [Fits,WordContract.contains,roll,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at sat
      simpa only [roll,Bool.not_false,↓reduceIte,UInt64.le_iff_toNat_le,word_roundtrip lo,word_roundtrip hi] using sat

private theorem fromEither {a b : Option α} (h : a.orElse (fun _ => b) = some x) : a = some x ∨ b = some x := by
  cases a <;> first | exact .inl h | exact .inr h

abbrev compared (q : CheckedProc) (rules : Contracts) := Refinement.comparison q rules (cacheTable (context q)) (caps q)

theorem comparison (src : Sources q rules pc s) (proper_ : Proper rules)
    (frame : AtFrame (context q) pc s) (visit : Vive.Analysis.Visit (RawStep q policy) init pc s)
    (at_ : q.code[pc]? = some (.step (.cmp cmp a b) i j))
    (taken : compared q rules pc cmp a b = some dir)
    (raw : runOp policy s m (.cmp cmp a b) = .ok out) : out.ok = dir := by
  obtain ⟨_,x,y,left,right,decision⟩ := Range.cmp_values raw
  rcases fromEither taken with first_|stored
  · rcases fromEither first_ with known|guarded
    · exact frame.decision .empty known at_ raw
    obtain ⟨al,ah⟩ := src.bounds proper_ left
    obtain ⟨bl,bh⟩ := src.bounds proper_ right
    exact decision.trans (cmp.onIntervals_sound al ah bl bh guarded)
  · exact decision.trans ((caps q).get.comparison_on_visit visit stored left right)

end ViveProofs.Packages.Refinements
