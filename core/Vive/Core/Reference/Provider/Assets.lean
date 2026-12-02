-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Ownership
import Vive.Core.Reference.FrameOccupancy.Execution

namespace Vive.Core.Reference.Provider
open FrameOccupancy Ownership

private theorem equal_sum (n : Nat) (f g : Nat → Nat) (same : ∀ j < n, f j = g j) :
    weight f (List.range n) = weight g (List.range n) :=
  congrArg List.sum (List.map_congr_left fun j member => same j (List.mem_range.mp member))

/-- Only the selected position can change in either table. -/
theorem delta (n i : Nat) (f g : Nat → Nat) (inside : i < n)
    (others : ∀ j < n, j ≠ i → f j = g j) :
    weight f (List.range n) + g i = weight g (List.range n) + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ,weight.append,weight.cons,weight.nil,Nat.add_zero]
    by_cases last : i = n
    · subst i
      rw [equal_sum n f g (fun j hit => others j (by omega) (by omega))]
      omega
    · have head := ih (by omega) (fun j hit => others j (by omega))
      rw [others n (by omega) (Ne.symm last)]
      omega

private theorem at_indices (a : Asset) (s : Slots) :
    a.frame s = weight (fun i => a.slot s[i]!) (List.range s.size) := by
  unfold Asset.frame weight
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro j left right
  have bound : j < s.size := by simpa using left
  simp [getElem!_pos s j bound]

theorem equal_frames (a : Asset) {before after : Slots} (size : before.size = after.size)
    (same : ∀ j < before.size, a.slot before[j]! = a.slot after[j]!) :
    a.frame before = a.frame after := by
  rw [at_indices,at_indices,← size]
  exact equal_sum _ _ _ same

theorem one_formal (a : Asset) {before after : Slots} (size : before.size = after.size) (inside : i < before.size)
    (same : ∀ j < before.size, j ≠ i → a.slot before[j]! = a.slot after[j]!) :
    a.frame before + a.slot after[i]! = a.frame after + a.slot before[i]! := by
  rw [at_indices,at_indices,← size]
  exact delta _ _ _ _ inside same

private theorem no_assets (a : Asset) (data : stored records t v)
    (light : disposable records (.data (Composition.layout records t)) = true) : a.value v = 0 :=
  omitted a (args := #[]) (v := some v) (fact := .data _) ⟨_,rfl,data⟩ light

/-- Retained descriptors never change. Scalar and other structurally
    disposable values carry no allocated capacity or owned identity. -/
def neutral (records : List Record) (d : Proc) (s : Slot) : Prop :=
  Foreign.Retained d s ∨ disposable records (.data (Composition.layout records s.ty)) = true

instance (records d s) : Decidable (neutral records d s) := by
  unfold neutral Foreign.Retained; infer_instance

theorem Contract.neutral_slot {j : Nat} (host : Contract (stored records) d args m out)
    (inputs : Composition.Inputs records d args) (formal : d.args[j]? = some s)
    (known : neutral records d s) (a : Asset) : a.slot args[j]! = a.slot out.slots[j]! := by
  obtain ⟨stage,written,same⟩ := host.frame
  rw [same]
  have present : args[j]!.isSome = s.live := by
    simpa only [CallInventory.value_eq_join] using inputs.present _ _ formal
  rcases known with retained | light
  · simp [commit_at formal,retained.1,retained.onExit]
  · have empty : a.slot args[j]! = 0 := by
      cases live : s.live
      · have vacant : args[j]! = none := by
          cases val : args[j]! <;> simp_all
        simp [vacant]
      · obtain ⟨v,hit,shape⟩ := inputs.stored _ _ formal live
        rw [hit,Asset.some]
        exact no_assets a shape light
    cases after : d.liveOnExit out.ok s
    · simp [commit_at formal,after,empty]
    cases live : s.live
    · obtain ⟨v,hit,shape⟩ := written.output (inputs := args) formal live after
      rw [hit,Asset.some,empty]
      exact (no_assets a shape light).symm
    · simp [commit_at formal,live,after]

def selfContained (records : List Record) (d : Proc) :=
  direct d && d.callback.isNone && d.args.all (fun slot => decide (neutral records d slot))

/-- In this profile the host may only change scoped bytes and
    resource-free values. No external stock assumption is needed. -/
theorem Contract.balanced (host : Contract (stored records) d args m out)
    (inputs : Composition.Inputs records d args) (safe : selfContained records d = true) :
    Ownership.Step args m out := by
  have writes := host.edits.confined.frame
  have size : args.size = out.slots.size := by
    obtain ⟨_,_,staged⟩ := host.frame
    simp [inputs.arity,staged,commit]
  have same (a : Asset) : a.frame args = a.frame out.slots := by
    apply equal_frames a size
    intro j hit
    rw [inputs.arity] at hit
    have keep := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 d.args[j] (List.getElem_mem hit)
    exact host.neutral_slot inputs (getElem?_pos d.args j hit) (of_decide_eq_true keep) a
  unfold Ownership.Step Balance
  rw [writes]
  refine ⟨Nat.le_refl _, fun a => ?_⟩
  dsimp only
  rw [same a]
  cases a <;> rfl

/-- Direct calls whose changed values carry no assets can use ordinary
    ownership accounting. Unrelated or unsupported leaves need never
    respond. The obligation refers only to typed occurrences. -/
theorem accounted
    (host : ∀ name callee leaf, Machine.findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        Composition.Inputs p.records callee.decl args →
        selfContained p.records callee.decl = true ∧ Contract (stored p.records) callee.decl args m out) :
    Ownership.Accounted p oracle := by
  constructor
  · intro name callee leaf found native args m state out final observed inputs
    obtain ⟨profile,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
    have abi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp profile).1).1
    exact response.supply abi inputs
  · intro name callee leaf found native args m state out final observed inputs _
    obtain ⟨profile,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
    exact response.balanced inputs profile

end Vive.Core.Reference.Provider
