-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Fixed

/-! Removing declarations outside a closed set of formal obligations
    preserves the exact masks inside it, regardless of enumeration. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

structure Portion (s t : Summaries) (a : Available) : Prop where
  rules : ∀ k, a k → ∀ vs, RuleOf s k vs ↔ RuleOf t k vs
  closed : ∀ k, a k → ∀ vs, RuleOf s k vs → Contains a vs

theorem Portion.symm (h : Portion s t a) : Portion t s a :=
  ⟨fun k m v => (h.rules k m v).symm,fun k m v r => h.closed k m v ((h.rules k m v).mpr r)⟩

theorem Portion.transfer (h : Portion s t a) (ready : a k) (ok : Possible s k) : Possible t k := by
  refine ⟨(fun x => a x ∧ Possible s x),?_,ready,ok⟩
  rintro j ⟨live,valid⟩
  obtain ⟨vs,rule,calls⟩ := possible_iff.mp valid
  exact ⟨vs,(h.rules j live vs).mp rule,fun n m => ⟨h.closed j live vs rule n m,calls n m⟩⟩

theorem Portion.same (h : Portion s t a) (ready : a k) : Possible s k ↔ Possible t k :=
  ⟨h.transfer ready,h.symm.transfer ready⟩

def mask (s : Summaries) (name : String) := (index (solve s)).getD name []

theorem mask_iff (h : Unique s) : i ∈ mask s n ↔ Possible s (n,i) := by
  rw [mask,Std.HashMap.getD_eq_getD_getElem?,index_lookup]
  exact position_iff h (k := (n,i))

theorem listing (h : Unique s) (r : (n,rs) ∈ s) : mask s n = slots (Possible s) rs := by
  rw [mask,Std.HashMap.getD_eq_getD_getElem?,index_lookup,selected h]
  split
  · rename_i empty_
    cases rs
    · simp [slots,List.lookup]
    rename_i row rest
    have m := flat_iff.mpr (show RuleOf s (n,row.1) row.2 from ⟨_,r,by simp⟩)
    rw [List.isEmpty_iff.mp empty_] at m
    cases m
  · rw [group_lookup,h.lookup r]
    rfl

theorem Portion.positions (p : Portion s t a) (h : Unique s) (w : Unique t) (x : (n,rs) ∈ s) (y : (n,rs) ∈ t)
    (keep : ∀ i, a (n,i)) : mask s n = mask t n := by
  rw [listing h x,listing w y]
  unfold slots
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  rintro ⟨i,vs⟩ r
  have inside := p.closed (n,i) (keep i) vs ⟨_,x,r⟩
  apply decide_eq_decide.mpr
  exact ⟨fun f j m => (p.same (inside j m)).mp (f j m),fun f j m => (p.same (inside j m)).mpr (f j m)⟩

end ViveProofs.Inputs
