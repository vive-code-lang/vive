-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts
import ViveProofs.Optimization.WordFacts.Joins

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

private theorem ready (ok : Accurate c s) (hit : Memo.ready? c v s = some k) :
    Covers (Origin c v) k := by
  unfold Memo.ready? at hit
  split at hit
  · cases hit; exact fun _ issued => one _ issued.cause
  · rename_i i
    cases hit
    intro x issued
    cases h : c.formals[i]?.join with
    | none => exact unknown x
    | some n => exact one _ (issued.cause n h)
  · exact ok _ _ hit

private def Accepts (c : Context) (root : SSA.Value) (v : Memo.Fresh s) : Memo.Frames c s → Prop
  | .nil => v.val = root
  | .push owner resume rest => (∀ k, Covers (Origin c v.val) k →
      Produces c (Covers (Origin c owner.val)) (resume k)) ∧ Accepts c root owner rest

private theorem drive (c : Context) (v : Memo.Fresh s) (job : Memo.Task c)
    (stack : Memo.Frames c s) (cache : Memo.Store s)
    (ok : Accurate c cache.val) (makes : Produces c (Covers (Origin c v.val)) job)
    (accepts : Accepts c root v stack) :
    let out := Memo.drive c v job stack cache
    Accurate c out.2.val ∧ Covers (Origin c root) out.1 := by
  induction v,job,stack,cache using Memo.drive.induct c with
  | case1 _ _ _ _ _ _ k hit ih =>
    rw [Memo.drive]
    split
    · rename_i _ got
      cases Option.some.inj (hit.symm.trans got)
      exact ih ok (makes k (ready ok hit)) accepts
    · rename_i other
      cases hit.symm.trans other
  | case2 _ _ _ src _ _ hit _ _ ih =>
    rw [Memo.drive]
    split
    · rename_i other
      cases hit.symm.trans other
    · exact ih (ok.put anything) (compute c src) ⟨makes,accepts⟩
  | case3 v _ _ =>
    rw [Memo.drive]
    change v.val = root at accepts
    subst root
    exact ⟨ok,makes⟩
  | case4 _ _ k _ _ _ t ih =>
    rw [Memo.drive]
    refine ih ?_ (accepts.1 k makes) accepts.2
    unfold t
    split
    · exact ok
    · exact ok.put makes

/-- Every cached answer applies to every dynamic instance of the key.
A query preserves this property of the entire definition cache. -/
theorem known_sound (c : Context) (v : SSA.Value) : Ensures (Accurate c) (Covers (Origin c v)) (known c v) := by
  intro s ok
  unfold known Memo.query
  split
  · rename_i k hit
    exact ⟨ok,ready ok hit⟩
  · rename_i miss
    have fresh := (Memo.pending miss s).symm.trans miss
    obtain ⟨valid,covers⟩ := drive c (root:=v) ⟨v,fresh⟩ _ .nil
      ⟨s.insert v {},Memo.Extends.self.install fresh⟩ (ok.put anything) (compute c v) rfl
    exact ⟨valid.put covers,covers⟩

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
