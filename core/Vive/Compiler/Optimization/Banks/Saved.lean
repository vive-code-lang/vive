-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Ticks

/-! A failed restore takes the same edge as a jump, and a save
followed by its restore produces the same slot update as a set. The
bank stack returns to its prior state even when other words are saved. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
abbrev Move (env : Methods) (p q : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i j : Nat)
    (a b : Context) (pc : Nat) (s : Slots) (held : Standard.Local) (ls rs : Rows) (w : World) :=
  let first := tick p cfg policy i (state a pc s held ls w)
  let target := tick q cfg policy j (state b pc s held rs w)
  Related env policy a b first target ∨ (env.fixed = false ∧ Related env policy a b (tick p cfg policy (i+1) first) target)

theorem empty_restore (h : Match env policy a.proc b.proc pc full s ls rs) (vacant : k ∉ full)
    (before : a.proc.code[pc]? = some (.step (.bank (.restore d k)) y n)) (after : b.proc.code[pc]? = some (.jump n))
    (dst : d < a.proc.decl.slots.length) (key_ : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨_,found⟩ := h.index key_
  left
  rw [pop_tick before found (h.bank dst),h.fresh _ _ vacant found,jump_tick after]
  exact .next (h.keep (h.seen.next after (.head _)) rfl (.jump after) pop_keys rfl)

theorem adjacent (compress : env.fixed = false) (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (follows_ : a.proc.code[y]? = some (.step (.bank (.restore d k)) dst bad))
    (after : b.proc.code[pc]? = some (.step (.set d target) dst no)) (same : readArg s x = readArg s target)
    (valid : d < a.proc.decl.slots.length) (key_ : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨id,found⟩ := h.index key_
  right
  refine ⟨compress,?_⟩
  rw [save_tick before (h.bank key_) h.banks,set_tick after,same]
  cases read : readArg s target with
  | error _ => exact .error
  | ok v =>
    simp only [Option.bind,Except.toOption]
    have next : (keys (afterSave s ls k v))[k]? = some (push v id) := key_push found
    have inside : d < (afterSave s ls k v).size := by simpa using h.bank valid
    rw [pop_tick follows_ next inside]
    have effect : runOp policy s w.memory (.set d target) = .ok ⟨true,write s d v,w.memory⟩ := by
      simp [runOp,read,write,pure,Except.pure,bind,Except.bind]
    exact .next (h.keep (h.seen.next after (.head _)) (by simp [write]) (.op after effect) pair_keys rfl)

theorem save_both (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.proc.code[pc]? = some (.step (.bank (.save k target)) y bad)) (same : readArg s x = readArg s target)
    (valid : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [save_tick before (h.bank valid) h.banks,save_tick after (h.other valid) h.size,←same]
  cases (readArg s x).toOption with
  | none => exact .error
  | some v =>
    apply Related.next
    refine ⟨h.seen.next after (.head _),h.width,by simpa using h.banks,?_,?_,h.history.step (.scheduled after .save)⟩
    · rw [saved_keys,saved_keys,h.same]
    · rw [saved_keys]; exact h.fresh.push

theorem restore_both (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (after : b.proc.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (dst : d < a.proc.decl.slots.length) (key_ : k < a.proc.decl.slots.length) : Move env p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨id,found⟩ := h.index key_
  have other : (keys rs)[k]? = some id := h.same ▸ found
  left
  rw [pop_tick before found (h.bank dst),pop_tick after other (h.other dst)]
  cases saved_ : id.saved with
  | nil =>
    apply Related.next
    refine ⟨h.seen.next after (.tail _ (.head _)),h.width,?_,?_,?_,h.history.step (.scheduled after .missing)⟩
    · simpa [physical] using h.banks
    · rw [pop_keys,pop_keys,h.same]
    · rw [pop_keys]; exact h.fresh.failed found saved_
  | cons v tail =>
    apply Related.next
    refine ⟨h.seen.next after (.head _),by simpa [write] using h.width,by simpa [write] using h.banks,?_,?_,h.history.step (.scheduled after .restored)⟩
    · rw [restored_keys,restored_keys,h.same]
    · rw [restored_keys]
      simpa [dirty] using h.fresh.pop (k := k)

end Vive.Compiler.Optimization.Banks
