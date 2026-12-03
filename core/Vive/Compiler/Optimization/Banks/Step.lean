-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Saved

/-! Replay each target transition with one or two source transitions.
Both activations share their entire slot array and scheduler world. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Bool}

theorem selected_pair (h : Match a b pc full s ls rs)
    (before : a.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.code[pc]? = some new) (paired : Pair a k x y new)
    (valid : k < a.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  unfold Pair at paired
  split at paired <;> try contradiction
  obtain ⟨dest,rfl,rfl,rfl,rfl⟩ := paired
  exact adjacent h before (by assumption) after dest valid

private theorem clean (simple : scalar op) : dirty full (.step op y n) = full := by
  unfold dirty
  cases op <;> first | contradiction | rfl

theorem ordinary (h : Match a b pc full s ls rs) (before : a.code[pc]? = some (.step op y n))
    (after : b.code[pc]? = some (.step op y n)) (simple : scalar op) : Move p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [plain_tick before simple,plain_tick after simple]
  cases ran : runOp policy s w.memory op with
  | error _ => exact .error
  | ok e =>
    have go := h.seen.next after (runOp_successor ran)
    rw [clean simple] at go
    exact .next (h.keep go (run_size ran) rfl rfl)

theorem choose (h : Match a b pc full s ls rs) (before : a.code[pc]? = some (.step .choice y n))
    (after : b.code[pc]? = some (.step .choice y n)) : Move p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [choice_tick before,choice_tick after]
  have edge : (if cfg.branch then y else n) ∈ Instr.successors (.step .choice y n) := by
    cases cfg.branch
    · exact .tail _ (.head _)
    · exact .head _
  exact .next (h.keep (h.seen.next after edge) rfl rfl rfl)

theorem advance (code : Body a b) (h : Match a b pc full s ls rs) : Move p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨src,dst,before,after,checked⟩ := accepted (code.all _ _ h.seen)
  unfold Rule at checked
  split at checked
  · subst dst; left; rw [ret_tick before,ret_tick after]; exact .done h.same
  · subst dst; left; rw [jump_tick before,jump_tick after]; exact .next (h.keep (h.seen.next after (.head _)) rfl rfl rfl)
  · subst dst; exact choose h before after
  · obtain ⟨width,paired|rfl⟩ := checked
    · exact selected_pair h before after paired width
    · exact save_both h before after width
  · obtain ⟨valid,idx,⟨fresh,rfl⟩|rfl⟩ := checked
    · exact empty_restore h fresh before after valid idx
    · exact restore_both h before after valid idx
  · obtain ⟨simple,rfl⟩ := checked
    exact ordinary h before after simple
  · contradiction

theorem tracks (code : Body a b) : Tracks p q cfg policy (Relation a b) := by
  intro i j s t related
  cases related with
  | error => left; exact .error
  | done h => left; exact .done h
  | next live => exact advance code live

end Vive.Compiler.Optimization.Banks
