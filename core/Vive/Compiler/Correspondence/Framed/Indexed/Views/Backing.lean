-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Path
import Vive.Compiler.Correspondence.ProviderEvents
import Vive.Core.Reference.FrameOccupancy.Backing

/-! Between a successful projection and its use by the next
    subscript, the child retains its descriptor and backing bytes. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order (Performs EffectOf Reached)
open Interleaving (valid)

private theorem object_mem (h : quiet (.object op)) (ran : runOp policy s mem (.object op) = .ok out) :
    out.mem = mem := by
  have spec : Result.Ensures (fun x => x.mem = mem) (runOp policy s mem (.object op)) := by
    cases op <;> try contradiction
    all_goals simp only [runOp,objectOp]
    all_goals repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | split
  unfold Result.Ensures at spec
  exact spec out ran

private theorem quiet_mem {op : Op} (ok : quiet op) (ran : runOp policy s m op = .ok out) (fit : valid m v) :
    Backing.Unchanged m out.mem v := by
  by_cases obj : ∃ x, op = .object x
  · obtain ⟨_,rfl⟩ := obj
    rw [object_mem ok ran]
    exact ⟨fit,rfl⟩
  exact Backing.unchanged ran (fun t eq => obj ⟨t,eq⟩)
    (fun _ _ _ _ eq => by rw [eq] at ok; contradiction)
    (fun _ _ _ _ eq => by rw [eq] at ok; contradiction) fit

theorem transmission (h : transmits dst op = true) (ran : Performs graph decl policy s op event ok t)
    (effect : EffectOf graph policy oracle event m state mem host) (fit : valid m v) :
    readByteView t dst = readByteView s dst ∧ Backing.Unchanged m mem v := by
  obtain ⟨slot,safe⟩ := Bool.and_eq_true_iff.mp h
  have same : liveAt t dst = liveAt s dst := Frame.Lifetime.unchanged (key:=.reg dst) ran slot
  refine ⟨by rw [readByteView,readByteView,same],?_⟩
  cases ran with
  | primitive raw => cases effect; exact quiet_mem safe raw fit
  | denied | scheduled => cases effect
  | declined | returned => contradiction

end Vive.Compiler.Correspondence.Framed.Indexed.Views
