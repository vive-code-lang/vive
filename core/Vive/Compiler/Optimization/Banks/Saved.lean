-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Ticks

/-! A failed restore takes the same edge as a jump, and a save
followed by its restore produces the same slot update as a set. The
bank stack returns to its prior state even when other words are saved. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Bool}
abbrev Move (p q : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i j : Nat)
    (a b : CheckedProc) (pc : Nat) (s : Slots) (held : Standard.Local) (ls rs : Rows) (w : World) :=
  Leads p cfg policy (Relation a b) i (j+1) (state a pc s held ls w) (tick q cfg policy j (state b pc s held rs w))

theorem empty_restore (h : Match a b pc full s ls rs) (vacant : full = false)
    (before : a.code[pc]? = some (.step (.bank (.restore d k)) y n)) (after : b.code[pc]? = some (.jump n))
    (dst : d < a.decl.slots.length) (key_ : k < a.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨_,found⟩ := h.index key_
  left
  rw [pop_tick before found (h.bank dst),h.fresh vacant _ _ found,jump_tick after]
  exact .next (h.keep (h.seen.next after (.head _)) rfl pop_keys rfl)

theorem adjacent (h : Match a b pc full s ls rs)
    (before : a.code[pc]? = some (.step (.bank (.save k x)) y n))
    (follows_ : a.code[y]? = some (.step (.bank (.restore d k)) dst bad))
    (after : b.code[pc]? = some (.step (.set d x) dst no))
    (valid : d < a.decl.slots.length) (key_ : k < a.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨id,found⟩ := h.index key_
  right
  rw [save_tick before (h.bank key_) h.banks,set_tick after]
  cases (readArg s x).toOption with
  | none => exact .error
  | some v =>
    simp only [Option.bind]
    have next : (keys (afterSave s ls k v))[k]? = some (push v id) := key_push found
    have inside : d < (afterSave s ls k v).size := by simpa using h.bank valid
    rw [pop_tick follows_ next inside]
    apply Related.next
    exact h.keep (h.seen.next after (.head _)) (by simp [write]) pair_keys rfl

theorem save_both (h : Match a b pc full s ls rs)
    (before : a.code[pc]? = some (.step (.bank (.save k x)) y n))
    (after : b.code[pc]? = some (.step (.bank (.save k x)) y n))
    (valid : k < a.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [save_tick before (h.bank valid) h.banks,save_tick after (h.other valid) h.size]
  cases (readArg s x).toOption with
  | none => exact .error
  | some v =>
    apply Related.next
    refine ⟨h.seen.next after (.head _),h.width,by simpa using h.banks,?_,by simp [dirty]⟩
    rw [saved_keys,saved_keys,h.same]

theorem restore_both (h : Match a b pc full s ls rs)
    (before : a.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (after : b.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (dst : d < a.decl.slots.length) (key_ : k < a.decl.slots.length) : Move p q cfg policy i j a b pc s held ls rs w := by
  obtain ⟨id,found⟩ := h.index key_
  have other : (keys rs)[k]? = some id := h.same ▸ found
  left
  rw [pop_tick before found (h.bank dst),pop_tick after other (h.other dst)]
  cases saved_ : id.saved with
  | nil =>
    exact .next (h.keep (h.seen.next after (.tail _ (.head _))) rfl pop_keys pop_keys)
  | cons v tail =>
    apply Related.next
    refine ⟨h.seen.next after (.head _),by simpa [write] using h.width,by simpa [write] using h.banks,?_,?_⟩
    · rw [restored_keys,restored_keys,h.same]
    · intro empty
      rw [h.fresh empty _ _ found] at saved_
      contradiction

end Vive.Compiler.Optimization.Banks
