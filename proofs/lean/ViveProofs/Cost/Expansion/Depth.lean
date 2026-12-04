-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Emission

/-! At most two frames are simultaneously active under the automatic leaf-folding policy. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Inlining (plan physical localDecl Chosen)

private def Final (ctx : Context) :=
  ∀ {n d}, Chosen ctx n d → ∀ {bs ret s w out}, Eval ctx d bs ret s w out → w.depth ≤ 1

private theorem Final.invoked (terminal : Final ctx)
    (ok : prepare ctx f ln s = .ok (some (d,c)) t) (e : Eval ctx d bs ret state w out) : w.depth ≤ 1 := by
  obtain ⟨_,_,pick⟩ := called ok
  exact terminal pick e

private theorem Final.scan (terminal : Final ctx) (history : Scan ctx f rows s w out) : w.depth ≤ 1 := by
  induction rows generalizing w s out with
  | nil => cases history; exact Nat.zero_le _
  | cons x xs ih =>
    cases history with
    | rejected _ => exact Nat.zero_le _
    | copied _ tail => have h := ih tail; exact h
    | failed ok c => have h := terminal.invoked ok c; exact h
    | refused ok c _ => have h := terminal.invoked ok c; exact h
    | called ok c _ tail => exact Nat.max_le.mpr ⟨terminal.invoked ok c,ih tail⟩

private theorem Final.short (terminal : Final ctx) (e : Eval ctx d bs ret s w out) : w.depth ≤ 2 := by
  cases e with
  | stopped _ => exact Nat.le_succ _
  | started _ history => exact Nat.succ_le_succ (terminal.scan history)

private theorem Final.emitted (terminal : Final ctx) (made : Emission ctx d w out) : w.depth ≤ 2 := by
  cases made with
  | plain _ => exact Nat.le_succ _
  | expanded _ hist => exact terminal.short hist

theorem leaf_depth (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaf : Inlining.Leaves i g m)
    (bounds : Inlining.Intervals (plan i g m))
    (run : FrameRun (plan i g m) entry named n w out) : w.depth ≤ 2 := by
  have last : Final (plan i g m) := by
    intro n d pick bs ret s k out result
    have annual := layer p idx leaf
    obtain ⟨w,_,eval,price⟩ := annual.supported bounds (annual.nested pick) pick.2 bs ret s
    obtain ⟨eq,_⟩ := result.unique eval
    have total := Nat.le_trans price.depth price.count
    simp only [calls,layered,Inlining.terminal p idx leaf pick.1,Nat.add_zero] at total
    rw [eq]; exact total
  obtain ⟨_,make,_⟩ := run
  exact last.emitted make

theorem Emission.unique (a : Emission ctx d w r) (b : Emission ctx d v t) : w = v ∧ r = t := by
  cases a with
  | plain off => cases b <;> simp_all
  | expanded flag hist =>
    cases b with
    | plain off => rw [off] at flag; contradiction
    | expanded _ second =>
      obtain ⟨rfl,rfl⟩ := hist.unique second
      exact ⟨rfl,rfl⟩

theorem FrameRun.unique (a : FrameRun ctx root named n w r) (b : FrameRun ctx root named n u t) : w = u ∧ r = t := by
  obtain ⟨_,e,rfl⟩ := a
  obtain ⟨_,h,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := e.unique h
  exact ⟨rfl,rfl⟩

end ViveProofs.Cost.Expansion
