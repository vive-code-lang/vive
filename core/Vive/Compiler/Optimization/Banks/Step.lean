-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Cleanup
import Vive.Compiler.Optimization.Banks.Copy
import Vive.Compiler.Optimization.Banks.Allocation
import Vive.Compiler.Optimization.Banks.Protocol
import Vive.Compiler.Optimization.Banks.Exchange

/-! Replay each target transition with one or two source transitions.
Both activations share their entire slot array and scheduler world. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}

theorem selected_pair (compress : env.fixed = false) (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.proc.code[pc]? = some new) (paired : Pair a.proc (aliases b.proc pc) k x y new)
    (valid : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  unfold Pair at paired
  split at paired <;> try contradiction
  split at paired <;> try contradiction
  obtain ⟨rfl,rfl,rfl,dest,match_⟩ := paired
  exact adjacent compress h before (by assumption) after (Correspondence.Frame.Homes.same_read match_ h.history.words) dest valid

theorem kept (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.proc.code[pc]? = some new) (same : Kept (aliases b.proc pc) k x y new)
    (valid : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  unfold Kept at same
  split at same <;> try contradiction
  obtain ⟨rfl,match_,rfl⟩ := same
  exact save_both h before after (Correspondence.Frame.Homes.same_read match_ h.history.words) valid

open Correspondence.Frame.Homes in
theorem literal (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.cmp f x rhs) y n)) (after : b.proc.code[pc]? = some dst)
    (folded : (chooseLiteral (aliases b.proc pc) f x rhs y n).map IR.Instruction.jump = some dst) :
    Move env p q cfg policy i j a b pc s held ls rs w := by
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

private theorem clean (simple : scalar op) : dirty env b.proc full (.step op y n) dst = full := by
  unfold dirty
  cases op <;> first | contradiction | rfl

private theorem passed (h : Match env policy a.proc b.proc pc full s ls rs)
    (site : b.proc.code[pc]? = some to_) (ok : ordinaryInstruction to_)
    (ran : perform to_ policy s mem = .ok out)
    (left : keys rows = keys ls) (right : keys rows' = keys rs) :
    Match env policy a.proc b.proc out.pc full out.slots rows rows' := by
  cases to_ with
  | ret _ | fault => contradiction
  | jump y =>
    cases ran
    exact h.keep (h.seen.next site (.head _)) rfl (.jump site) left right
  | step op y n =>
    cases raw : runOp policy s mem op <;> simp [perform,raw] at ran <;> cases ran
    have go := h.seen.next site (runOp_successor raw) (directScalar ok)
    rw [clean ok] at go
    exact h.keep go (run_size raw) (.op site raw) left right

theorem replacement (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some src) (after : b.proc.code[pc]? = some dst)
    (simple : ordinaryInstruction src) (pass : revised (knowledge env b.proc pc) src dst) :
    Move env p q cfg policy i j a b pc s held ls rs w := by
  have facts := h.history.observed
  obtain ⟨right,check⟩ := Bool.and_eq_true_iff.mp pass
  have rule := ((checkPlaces [] (fun _ => []) (knowledge env b.proc pc) src dst).get check).down
  have both := rule.step (t := s) (mem := w.memory) (policy := policy) facts rfl
  left
  rw [ordinary_tick before simple,ordinary_tick after right]
  generalize l : perform src policy s w.memory = x at both ⊢
  generalize r : perform dst policy s w.memory = z at both ⊢
  cases both with
  | error => exact .error
  | done slots =>
    cases unmasked slots
    exact .next (passed h after right r unchanged unchanged)

theorem ordinary (h : Match env policy a.proc b.proc pc full s ls rs) (before : a.proc.code[pc]? = some (.step op y n))
    (after : b.proc.code[pc]? = some (.step op y n)) (simple : scalar op) : Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [plain_tick before simple,plain_tick after simple]
  cases ran : runOp policy s w.memory op with
  | error _ => exact .error
  | ok e =>
    have go := h.seen.next after (runOp_successor ran) (directScalar simple)
    rw [clean simple] at go
    exact .next (h.keep go (run_size ran) (.op after ran) changes_keeps changes_keeps)

theorem choose (h : Match env policy a.proc b.proc pc full s ls rs) (before : a.proc.code[pc]? = some (.step .choice y n))
    (after : b.proc.code[pc]? = some (.step .choice y n)) : Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [choice_tick before,choice_tick after]
  have edge : (if cfg.branch then y else n) ∈ Instr.successors (.step .choice y n) := by
    cases cfg.branch
    · exact .tail _ (.head _)
    · exact .head _
  exact .next (h.keep (h.seen.next after edge) rfl (.scheduled after .choice) rfl rfl)

private theorem transferCopy {start : Arg} (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.copy d off src start len)) y n))
    (after : b.proc.code[pc]? = some (.step (.bank (.copy d off src start len)) y n))
    (dst : d < a.proc.decl.slots.length) (source : src < a.proc.decl.slots.length) :
    Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [copy_tick before (h.bank dst) (h.bank source) h.banks,
      copy_tick after (h.other dst) (h.other source) h.size]
  cases raw : copied s d off src start len with
  | none => exact .error
  | some out =>
    have event := copied_event (decl := b.proc.decl) raw
    have next : (if out.isSome then y else n) ∈ Instr.successors (.step (.bank (.copy d off src start len)) y n) := by
      cases out.isSome <;> first | exact .head _ | exact .tail _ (.head _)
    exact .next (h.keep (h.seen.next after next) event.size (.scheduled after event) (copy_keys d out) (copy_keys d out))

theorem action (before : a.proc.code[pc]? = some src) (after : b.proc.code[pc]? = some dst)
    (checked : Rule env a.proc b.proc pc full src dst) (nonreturn : ∀ ok, src ≠ .ret ok)
    (h : Match env policy a.proc b.proc pc full s ls rs) : Move env p q cfg policy i j a b pc s held ls rs w := by
  unfold Rule at checked
  split at checked
  · exact (nonreturn _ rfl).elim
  · subst dst; left; rw [jump_tick before,jump_tick after]; exact .next (h.keep (h.seen.next after (.head _)) rfl (.jump after) rfl rfl)
  · split at checked
    · subst dst; exact choose h before after
    · subst dst; exact allocate h before after .words .words rfl
    · subst dst; exact exchange h before after
    · unfold Allocation at checked
      split at checked <;> try contradiction
      obtain ⟨rfl,rfl,rfl,count⟩ := checked
      apply allocate h before after .alloc .alloc
      simp only [runOp,Correspondence.Frame.Homes.same_read count h.history.words]
    · obtain ⟨rfl,l,r⟩ := checked
      exact allocate h before after (.reserve l) (.reserve r) rfl
    · obtain ⟨rfl,d,src⟩ := checked
      exact transferCopy h before after d src
    · obtain ⟨rfl,layout⟩ := checked
      exact together h layout before after
    · obtain ⟨width,paired|same⟩ := checked
      · exact selected_pair paired.1 h before after paired.2 width
      · exact kept h before after same width
    · obtain ⟨valid,idx,⟨fresh,rfl⟩|rfl⟩ := checked
      · exact empty_restore h fresh before after valid idx
      · exact restore_both h before after valid idx
    · obtain ⟨edge,rfl⟩ := checked
      exact protocol h before after edge
    · rcases checked with rfl|folded|other
      · exact ordinary h before after rfl
      · exact literal h before after folded
      · exact replacement h before after rfl other
    · obtain ⟨simple,rfl|other⟩ := checked
      · exact ordinary h before after simple
      · exact replacement h before after simple other
  · contradiction

end Vive.Compiler.Optimization.Banks
