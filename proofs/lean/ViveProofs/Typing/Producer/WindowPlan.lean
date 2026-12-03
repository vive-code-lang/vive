-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Reaching

/-! A descriptor can expire while its window is destined for the
    caller. Determine whether retirement affects each outgoing slot,
    and locate its surviving lender from the reaching definitions. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.Retirement (Ready Direct)
open Residence (every clear Tracked)

def windowSource (g : Env) (code : Array Instr) (pc : Nat) (ends : List Nat) (i : Nat) :=
  (∀ j ∈ ends, j < g.slots.size ∧ clear j g code pc i) ∨
    ∃ j ∈ ends, ends = [j] ∧ every (· == .borrowed j) g code pc i ∧
      ∃ k ∈ List.range g.slots.size, j ≠ k ∧ every (· == .borrowed k) g code pc j

instance : Decidable (windowSource g code pc ends i) := by unfold windowSource; infer_instance

private theorem window (shape : windowSource g code pc ends i) (seen : Tracked g code pc f) : Direct f ends i := by
  rcases shape with no | ⟨j,_,rfl,input,k,_,ne,source⟩
  · left
    apply List.any_eq_false.mpr
    intro parent held
    intro active
    obtain ⟨hi,clear_⟩ := no parent (List.contains_iff_mem.mp active)
    exact seen.clear hi clear_ held
  right
  have h := seen.exactSlot (st:=.borrowed j) rfl input
  have p := seen.exactSlot (st:=.borrowed k) rfl source
  exact ⟨j,k,rfl,ne,by rw [h]; exact Check.Flow.Retirement.single _,by rw [p]; exact Check.Flow.Retirement.single _⟩

def endingAt : Instr → List Nat
  | .step op .. => endingSlots op
  | _ => []

def WindowPlan (g : Env) (code : Array Instr) :=
  let windows := returnedWindows g
  windows.isEmpty ∨ ∀ site ∈ code.toList.zipIdx, ∀ i ∈ windows, windowSource g code site.2 (endingAt site.1) i

instance : Decidable (WindowPlan g code) := by unfold WindowPlan; infer_instance

theorem WindowPlan.ready (h : WindowPlan g code) (seen : Tracked g code pc f) (fetch : code[pc]? = some (.step op y n)) :
    Ready g f op := by
  intro i mem
  rcases h with empty | all
  · simp [List.isEmpty_iff.mp empty] at mem
  exact window (all (.step op y n,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch)) i mem) seen

end ViveProofs.Typing.Producer
