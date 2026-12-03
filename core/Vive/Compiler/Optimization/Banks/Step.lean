-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Cleanup
import Vive.Compiler.Optimization.Banks.Allocation
import Vive.Compiler.Optimization.Banks.Protocol
import Vive.Compiler.Optimization.Banks.Chain

/-! Replay each target transition with one or two source transitions.
Both activations share their entire slot array and scheduler world. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}

theorem selected_pair (h : Match policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.proc.code[pc]? = some new) (paired : Pair a.proc (aliases b.proc pc) k x y new)
    (valid : k < a.proc.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  unfold Pair at paired
  split at paired <;> try contradiction
  obtain ⟨dest,rfl,rfl,match_,rfl⟩ := paired
  exact adjacent h before (by assumption) after (Correspondence.Frame.Homes.same_read match_ h.history.words) dest valid

theorem kept (h : Match policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.proc.code[pc]? = some new) (same : Kept (aliases b.proc pc) k x y new)
    (valid : k < a.proc.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  unfold Kept at same
  split at same <;> try contradiction
  obtain ⟨rfl,match_,rfl⟩ := same
  exact save_both h before after (Correspondence.Frame.Homes.same_read match_ h.history.words) valid

open Correspondence.Frame.Homes in
theorem literal (h : Match policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.cmp f x rhs) y n)) (after : b.proc.code[pc]? = some dst)
    (folded : (chooseLiteral (aliases b.proc pc) f x rhs y n).map IR.Instruction.jump = some dst) :
    Move p q cfg policy i j a b pc s held ls rs w := by
  unfold chooseLiteral at folded
  split at folded <;> try contradiction
  rename_i u v l r
  cases folded
  have hx := (original_reads h.history.words x).1.symm
  have hy := (original_reads h.history.words rhs).1.symm
  rw [l] at hx
  rw [r] at hy
  change readArg s x = .ok u at hx
  change readArg s rhs = .ok v at hy
  have value : runOp policy s w.memory (.cmp f x rhs) = .ok ⟨f.eval u v,s,w.memory⟩ := by
    simp [runOp,hx,hy,pure,Except.pure,bind,Except.bind]
  left
  rw [plain_tick before rfl,value,jump_tick after]
  exact .next (h.keep (h.seen.next after (.head _)) rfl (.jump after) rfl rfl)

private theorem clean (simple : scalar op) : dirty b.proc full (.step op y n) dst = full := by
  unfold dirty
  cases op <;> first | contradiction | rfl

theorem ordinary (h : Match policy a.proc b.proc pc full s ls rs) (before : a.proc.code[pc]? = some (.step op y n))
    (after : b.proc.code[pc]? = some (.step op y n)) (simple : scalar op) : Move p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [plain_tick before simple,plain_tick after simple]
  cases ran : runOp policy s w.memory op with
  | error _ => exact .error
  | ok e =>
    have go := h.seen.next after (runOp_successor ran)
    rw [clean simple] at go
    exact .next (h.keep go (run_size ran) (.op after ran) changes_keeps changes_keeps)

theorem choose (h : Match policy a.proc b.proc pc full s ls rs) (before : a.proc.code[pc]? = some (.step .choice y n))
    (after : b.proc.code[pc]? = some (.step .choice y n)) : Move p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [choice_tick before,choice_tick after]
  have edge : (if cfg.branch then y else n) ∈ Instr.successors (.step .choice y n) := by
    cases cfg.branch
    · exact .tail _ (.head _)
    · exact .head _
  exact .next (h.keep (h.seen.next after edge) rfl (.scheduled after .choice) rfl rfl)

theorem action (before : a.proc.code[pc]? = some src) (after : b.proc.code[pc]? = some dst)
    (checked : Rule a.proc b.proc pc full src dst) (nonreturn : ∀ ok, src ≠ .ret ok)
    (h : Match policy a.proc b.proc pc full s ls rs) : Move p q cfg policy i j a b pc s held ls rs w := by
  unfold Rule at checked
  split at checked
  · exact (nonreturn _ rfl).elim
  · subst dst; left; rw [jump_tick before,jump_tick after]; exact .next (h.keep (h.seen.next after (.head _)) rfl (.jump after) rfl rfl)
  · subst dst; exact choose h before after
  · subst dst; exact allocate h before after
  · obtain ⟨rfl,layout⟩ := checked
    exact together h layout before after
  · obtain ⟨width,paired|same⟩ := checked
    · exact selected_pair h before after paired width
    · exact kept h before after same width
  · obtain ⟨valid,idx,⟨fresh,rfl⟩|rfl⟩ := checked
    · exact empty_restore h fresh before after valid idx
    · exact restore_both h before after valid idx
  · obtain ⟨edge,rfl⟩ := checked
    exact protocol h before after edge
  · rcases checked with rfl|folded
    · exact ordinary h before after rfl
    · exact literal h before after folded
  · obtain ⟨simple,rfl⟩ := checked
    exact ordinary h before after simple
  · contradiction

theorem tracks (linked : Linked p q names) : Tracks p q cfg policy (Whole names policy) := by
  rintro i j s t ⟨inner,a,b,path,related⟩
  cases related with
  | error => left; exact path.matching .error
  | done h => left; exact path.matching (.done h)
  | next live =>
    obtain ⟨src,dst,before,after,⟨step,post⟩|call⟩ := accepted (path.code.all _ _ live.seen)
    · by_cases ret : ∃ ok, src = .ret ok
      · obtain ⟨_,rfl⟩ := ret
        cases step
        left
        exact path.returning live before after post
      rcases action (i := i) (j := j) before after step (fun _ h => ret ⟨_,h⟩) live with one|two
      · left; exact path.matching one
      · right; exact path.matching two
    · left
      exact path.entering linked live before after call

end Vive.Compiler.Optimization.Banks
