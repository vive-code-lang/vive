-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Physical
import Vive.Core.Reference.InstructionStep

/-!
# Retained by-value positions under permitted IEEE operations

Each reached formal position needed for an omitted C writeback
keeps its entry value throughout the activation. The retention
table covers transitive forwarded arguments and cycles. A
noncanonical NaN may change its arithmetic destination, while
all separately retained positions keep their original bits.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Native.FloatingC.Group (Member Bridge)

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc i j : Nat} {s : Slots}

variable {r : Transfers.Retention p seeds} {start : Slots}

abbrev Kept (r : Transfers.Retention p seeds) (f : Member p u) (start out : Slots) :=
  ∀ i, (f.key.1,i) ∈ r.claims → out[i]? = start[i]?

theorem Kept.same : Kept r f s s := fun _ _ => rfl

private theorem scalar_safe (h : Transfers.preservesInput d i (.step (.scalar dst op) yes no) = true) : dst ≠ i := by
  have h' : CallFrame.keeps {} i true (.scalar dst op) := (Bool.and_eq_true_iff.mp h).1
  apply Ne.symm
  simpa [CallFrame.keeps, Range.writtenSlots, beq_eq_false_iff_ne] using h'

private theorem keeps {start last : Machine.Frame}
    (step : Machine.Permitted p policy start [] mem (.next last [] after))
    (all_ : start.proc.code.all (Transfers.preservesInput start.proc.decl i)) : last.slots[i]? = start.slots[i]? := by
  have same {ins : Instr} (fetch : start.proc.code[start.pc]? = some ins) : Transfers.preservesInput start.proc.decl i ins :=
    Array.all_eq_true_iff_forall_mem.mp all_ ins (Array.mem_of_getElem? fetch)
  cases step with
  | ordinary ran =>
    cases InstructionStep.observed ran with
    | jump _ | refused _ _ => rfl
    | op hit raw => exact Transfers.primitiveInput (same hit) raw
  | scalar hit effect => exact effect.frame.2 _ (scalar_safe (same hit))

theorem Kept.move (h : Kept r f start s) (step : Flow.Move p policy choose m (Frame f pc s) (Frame f k next)) :
    Kept r f start next := by
  intro i claim
  exact (keeps step.allowed (r.accepted claim f.view.selected).2.1).trans (h _ claim)

theorem Kept.restore (h : Kept r b.caller start s) (valid : b.Valid r.claims) (fetch : b.Source)
    (child : Kept r b.callee (initialSlots b s) out) (room : b.call.args.length ≤ out.size) :
    Kept r b.caller start (afterSlots b s out) := by
  intro i claim
  have returned : (afterSlots b s out)[i]? = s[i]? := by
    apply Transfers.caller (prepare_empty ..)
    intro _
    refine ⟨by simpa using room, ?_⟩
    intro j pair whole
    have inside : j < (arguments b s).size := by
      simpa [arguments] using (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
    have same := r.called claim b.caller.view.selected (site fetch) pair whole
    rw [← show b.callee.key.1 = b.call.name from congrArg Prod.fst valid.1] at same
    rw [CallInventory.value_eq_join, child j same, initialSlots, entrySlots_arg inside,
      ← CallInventory.value_eq_join]
  exact returned.trans (h _ claim)

end ViveProofs.Renderer.Floating.Group
