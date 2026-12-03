-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Layout

/-! Allocation establishes the same values as argument passing to
    the isolated call frame. A pointer denotes its live caller cell.
    Every fresh cell lies above the caller's allocation limit. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar Vive.C.Scalar.Shared
variable {f : Frame} {site : Invocation} {addr : Address} {n i : Nat}
variable {params : List Variable} {locals heap child : Store}

theorem storage (w : Worker B) (xs : List Int) : Bounded w.vars.length (w.storage xs) := by
  intro i outside
  simp [Worker.storage,List.getElem?_eq_none outside]

theorem allocated (ok : site.accepts params (f.resolve addr) heap) (good : Valid f heap) :
    (f.nest site addr n).view (f.allocate site addr params locals heap) =
      fun i => if i < params.length then site.transferred params addr (f.view heap) i else locals i := by
  funext i
  change f.allocate site addr params locals heap ((f.nest site addr n).slot i) = _
  cases arg : borrowed site addr i with
  | none =>
    have fresh : ¬ f.limit + i < f.limit := by omega
    have undo : f.limit + i - f.limit = i := by omega
    simp [fresh_slot arg,Frame.allocate,fresh,undo,physical,arg,converted]
  | some k =>
    have accepted := (accepts_iff good.distinct).mp ok
    obtain ⟨inside,c,read,parent⟩ := points_to accepted arg
    rw [borrowed_slot arg,Frame.allocate,if_pos ((loan good ok).live arg),if_pos inside,read]
    exact parent

theorem prepared (good : Valid f heap) :
    (f.acquire site addr params locals heap).map (f.nest site addr n).view =
      site.enter params locals addr (f.view heap) := by
  unfold Frame.acquire Invocation.enter
  by_cases ok : site.accepts params (f.resolve addr) heap
  · rw [if_pos ok,if_pos ((accepts_iff good.distinct).mp ok)]
    exact congrArg some (allocated ok good)
  · rw [if_neg ok,if_neg (mt (accepts_iff good.distinct).mpr ok)]
    rfl

private theorem bounded (fits : params.length ≤ n) (bound : Bounded n locals) :
    Bounded (f.nest site addr n).limit (f.allocate site addr params locals heap) := by
  intro k outside
  change f.limit + n ≤ k at outside
  have past : ¬ k < f.limit := by omega
  have late : ¬ k - f.limit < params.length := by omega
  simp only [Frame.allocate,if_neg past,if_neg late]
  exact bound _ (by omega)

theorem acquired (good : Valid f heap) (fits : params.length ≤ n) (bound : Bounded n locals)
    (ok : f.acquire site addr params locals heap = some child) :
    Loan f site addr ∧ Valid (f.nest site addr n) child ∧ ∀ k, k < f.limit → child k = heap k := by
  unfold Frame.acquire at ok
  split at ok <;> try contradiction
  rename_i accepted
  cases ok
  have ptr := loan good accepted
  exact ⟨ptr,⟨ptr.nested,bounded fits bound⟩,fun _ h => if_pos h⟩

theorem restored_initial (good : Valid f heap) (ok : f.acquire site addr params locals heap = some child) :
    f.release child = heap := by
  unfold Frame.acquire at ok
  split at ok <;> try contradiction
  cases ok
  funext i
  by_cases pos : i < f.limit
  · simp [Frame.release,Frame.allocate,pos]
  · simp [Frame.release,pos,good.bounded i (Nat.le_of_not_gt pos)]

end ViveProofs.Renderer.Shared
