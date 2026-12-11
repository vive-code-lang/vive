-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts
import ViveProofs.Optimization.WordFacts.Joins

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

private theorem complete {find : Memo.Lookup c (Memo.Store seed)}
    (ok : ∀ v mem, Ensures (fun x => Accurate c x.val) (Covers (Origin c v)) (find v mem)) (fresh : Accurate c seed) :
    let out := Memo.compute find v ⟨seed,.self⟩
    Accurate c (out.2.val.insert v out.1) ∧ Covers (Origin c v) out.1 := by
  obtain ⟨cache,covers⟩ := compute ok v ⟨seed,.self⟩ fresh
  exact ⟨cache.put covers,covers⟩

private theorem query (c : Context) (v : SSA.Value) (s : Cache) (h : Accurate c s) :
    Accurate c (Memo.query c v s).val.2 ∧ Covers (Origin c v) (Memo.query c v s).val.1 := by
  induction v,s using Memo.query.induct c with
  | case1 s n =>
    rw [Memo.query]
    exact ⟨h,fun _ issued => one _ issued.cause⟩
  | case2 s i =>
    rw [Memo.query]
    refine ⟨h,fun x issued => ?_⟩
    cases hit : c.formals[i]?.join with
    | none => exact unknown x
    | some n => exact one _ (issued.cause n hit)
  | case3 s v nlit ninput f hit =>
    rw [Memo.query.eq_3 _ _ _ nlit ninput]
    split
    · exact ⟨h,h _ _ (by assumption)⟩
    · rename_i wrong; rw [hit] at wrong; cases wrong
  | case4 s v nlit ninput hit seed ih _ _ =>
    rw [Memo.query.eq_3 _ _ _ nlit ninput]
    split
    · rename_i wrong; rw [hit] at wrong; cases wrong
    · refine complete ?_ (h.put anything)
      exact fun w mem t ht => ih w mem t ht

/-- Every cached answer applies to every dynamic instance of the key.
A query preserves this property of the entire definition cache. -/
theorem known_sound (c : Context) (v : SSA.Value) : Ensures (Accurate c) (Covers (Origin c v)) (known c v) :=
  query c v

theorem wordFacts_sound (c : Context) (w : Word) : Ensures (Accurate c) (Covers (Reads (Origin c) w)) (wordFacts c w) := by
  cases w with
  | use v => exact known_sound c v
  | literal n => exact Ensures.pure_ one
  | load _ => exact Ensures.pure_ anything

def At (c : Context) (pc : Nat) (v : SSA.Value) (x : UInt64) :=
  Origin c v x ∧ Satisfies (sitePredicate c pc v) x

def Occupies (c : Context) (pc slot : Nat) (x : UInt64) :=
  ∀ v, c.p.graph.valueAt? pc slot = some v → At c pc v x

theorem slotAt_sound (c : Context) (pc slot : Nat) :
    Ensures (Accurate c) (Covers (Occupies c pc slot)) (slotAt c pc slot) := by
  unfold slotAt
  split
  · rename_i v found
    apply (known_sound c v).then_
    intro f good
    apply Ensures.pure_
    intro x h
    obtain ⟨v,u⟩ := h _ found
    exact atSite_sound (good _ v) u
  · exact Ensures.pure_ anything

end ViveProofs.Optimization.WordFacts
