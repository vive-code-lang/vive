-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Profile

/-! An admitted transfer publishes a staged value only on its declared exit. -/
namespace Vive.Core.Foreign

theorem descriptor_exits (d : Proc) (s : Slot) (h : s.ty = .buf elem) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  simp [transfersOnSuccess, h]

theorem word_buffer_exits (d : Proc) (s : Slot) (h : s.ty = .buf .word) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  exact descriptor_exits d s h

/-- A vacant buffer output is copied from staging exactly on the successful
foreign exit. A refusing provider cannot publish its staged descriptor. -/
theorem descriptor_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf elem) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  obtain ⟨yes,no⟩ := (descriptor_exits d s buffer).mp admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.liveOnExit]

theorem buffer_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf .word) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  exact descriptor_output_publication atArg buffer vacant admitted ok

/-- The emitter publishes a fresh staged value exactly on success. On refusal
    the provider may have written none, some, or all of its fields. -/
theorem record_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (admitted : recordOutput? records d s = some fields) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  have fresh : d.isFreshSuccessResult s = true := by
    cases entry : d.isFreshSuccessResult s with
    | true => rfl
    | false =>
      unfold recordOutput? at admitted
      split at admitted <;> simp_all [guard] <;> cases admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.isFreshSuccessResult, Proc.liveOnExit]

/-- Writes form a subsequence of the declaration order, so each formal index
    occurs at most once, even when an unchecked exit repeats a name. -/
theorem writeIndices_sublist (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Sublist (List.range d.args.length) := by
  have sub : (exitWrites d (vacantParams d.args.zipIdx) ok).Sublist d.args.zipIdx :=
    List.filter_sublist.trans List.filter_sublist
  simpa [List.range_eq_range'] using sub.map Prod.snd

theorem writeIndices_nodup (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Nodup :=
  (writeIndices_sublist d ok).nodup List.nodup_range

end Vive.Core.Foreign
