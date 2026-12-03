-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Flow
import Vive.Core.ScalarForwarding
import Vive.Core.ByteInputsProof

/-! Selected word and descriptor positions keep the original slot
    value at every live reference-machine visit. This includes
    scheduler actions, refusals, recursive activations and native
    providers that satisfy the declared input mask. -/
namespace ViveProofs.Inputs
open Vive.Core Reference

theorem Kind.primitive {k : Kind} (permit : k.permits p i (.step op y n)) (run : runOp policy s m op = .ok out) :
    out.slots[i]? = s[i]? := by
  by_cases call_ : ∃ name ts args ws, op = .call name ts args ws
  · obtain ⟨_,_,_,_,rfl⟩ := call_
    contradiction
  have non : ∀ name ts args ws, op ≠ .call name ts args ws := fun _ _ _ _ e => call_ ⟨_,_,_,_,e⟩
  cases k
  · rw [Kind.permits.eq_2 _ _ _ _ _ non] at permit
    obtain ⟨w,known,except⟩ := Range.preservesSlot_on_edge permit out.ok
    exact Range.reference_writes run known i except
  · rw [Kind.permits.eq_3 _ _ _ _ _ non] at permit
    exact ScalarInputs.primitive_keeps run permit

private theorem observed {k : Kind} (permit : k.permits p i (.step op y n)) (step : Provider.Observed d op s ok next) :
    next[i]? = s[i]? := by
  cases step <;> first | rfl | (cases k <;> contradiction)

theorem returned (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (known : ∀ j, (i,j) ∈ args.zipIdx → result[j]? = actual[j]?) :
    (restoreArgs (moveArgs s args) args (restoreParents parents result))[i]? = s[i]? := by
  by_cases passed : i ∈ args
  · by_cases bound : i < s.size
    · rw [Array.getElem?_eq_getElem bound,←getElem!_pos s i bound]
      obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp passed
      apply ByteInputs.call_restore (by simpa [moveArgs_size] using bound) ⟨(i,j),List.mk_mem_zipIdx_iff_getElem?.mpr here,rfl⟩
      rintro ⟨a,j⟩ pair rfl
      exact ByteInputs.restores_input prepared pair (known _ pair)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt bound),Array.getElem?_eq_none]
      simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt bound
  · exact Range.call_other _ _ _ _ passed

theorem at_entry (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (m : (i,j) ∈ args.zipIdx) : (entrySlots q actual)[j]? = actual[j]? := by
  rw [entrySlots,Array.getElem?_append_left]
  rw [prepare_size prepared]
  exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp m)).1

private theorem at_pc {k : Kind} {pc : Nat} (a : k.accepts q p i) (read : q.code[pc]? = some ins) : k.permits p i ins :=
  a.2 ins (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using read))

private theorem authorizes {k : Kind} {pc : Nat} (a : k.accepts q p i)
    (site : q.code[pc]? = some (.step (.call name ts args ws) y n)) (m : (i,j) ∈ args.zipIdx) : p (name,j) :=
  (at_pc a site j (List.mk_mem_zipIdx_iff_getElem?.mp m)).1

variable {slots : Slots}

private theorem holds (d : Distinct g) (path : Provider.History g policy (Preserves g root) q args pc slots) (k : Kind) :
    ∀ n i, Flow g root (n,i) → g.findProc? n = some q → k.accepts q (k.allow g) i → slots[i]? = args[i]? := by
  induction path with
  | entry => exact fun _ _ _ _ _ => rfl
  | jump _ _ h | windowRefused _ _ _ h | denied _ _ _ h => exact h
  | op _ ins raw ih => exact fun n i live origin ok => (Kind.primitive (at_pc ok ins) raw).trans (ih n i live origin ok)
  | scheduled _ ins step ih => exact fun n i live origin ok => (observed (at_pc ok ins) step).trans (ih n i live origin ok)
  | call _ site prep found child ret ih ihChild =>
    intro n i live origin ok
    rw [←Checked.findProc?_eq] at found
    apply Eq.trans _ (ih n i live origin ok)
    apply returned prep
    intro j m
    have yes := (k.accepted d found).mp (authorizes ok site m)
    exact (ihChild _ j (live.advance origin site m) found yes).trans (at_entry prep m)
  | native _ site prep found _ supplied ih =>
    intro n i live origin ok
    rw [←Checked.findProc?_eq] at found
    apply Eq.trans _ (ih n i live origin ok)
    apply returned prep
    intro j m
    apply supplied
    rw [(d.find.mp found).2]
    exact live.advance origin site m

theorem Kind.preserved (k : Kind) (d : Distinct g) (q_ : g.findProc? n = some q) (pos : k.allow g (n,i))
    (path : Provider.History g policy (Preserves g (n,i)) q args pc slots) : slots[i]? = args[i]? :=
  holds d path k n i .root q_ ((k.accepted d q_).mp pos)

theorem history (d : Distinct g) (q_ : g.findProc? n = some q) (owned : Owned q)
    (pos : i ∈ (InputPlan.analyze g).getD n []) (input : ¬ HoldsRef q i)
    (path : Provider.History g policy (Preserves g (n,i)) q args pc slots) : slots[i]? = args[i]? := by
  obtain ⟨kind,ok⟩ := ((at_worker d q_).mp pos).value owned input
  rw [(d.find.mp q_).2] at ok
  exact kind.preserved d q_ ok path

theorem execution (d : Distinct g) (q_ : g.findProc? n = some q) (owned : Owned q)
    (pos : i ∈ (InputPlan.analyze g).getD n []) (input : ¬ HoldsRef q i)
    (given : Supplies g oracle (n,i))
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m host (.returned ok out) mem final) :
    out[i]? = (entrySlots q args)[i]? := by
  obtain ⟨pc,path,_⟩ := Provider.Execution.history given run
  exact history d q_ owned pos input path

end ViveProofs.Inputs
