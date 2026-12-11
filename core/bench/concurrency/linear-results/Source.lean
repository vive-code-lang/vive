-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Command
import Vive.Compiler.Load
import Vive.Core.Run

namespace Vive.Core.LinearResult
open Reference

private def recover : Array Instr := #[
  .step (.unpack 0 [2]) 1 1, .step (.pack 1 [2]) 2 2, .ret true]

private def selecting : Array Instr := #[
  .step (.unpack 0 [2]) 1 1, .step (.call "next_raw" [] [2,3] []) 2 5,
  .step (.pack 0 [2]) 3 3, .step (.pack 1 [0,3]) 4 4, .ret true,
  .step (.pack 0 [2]) 6 6, .ret false]

private def taking : Array Instr := #[
  .step (.unpack 0 [1,4]) 1 1, .step (.unpack 1 [3]) 2 2,
  .step (.call "take_raw" [] [3,4,5] []) 3 6,
  .step (.pack 2 [5]) 4 4, .step (.pack 1 [3]) 5 5, .ret true,
  .step (.pack 1 [3]) 7 7, .ret false]

private def startWitness (d : CheckedProc) : Option (PLift (d.code = recover)) :=
  match h : d.code.toList with
  | [.step (.unpack 0 [2]) 1 1, .step (.pack 1 [2]) 2 2, .ret true] =>
    some ⟨by apply Array.toList_inj.mp; rw [h]; rfl⟩
  | _ => none

private def selectWitness (d : CheckedProc) : Option (PLift (d.code = selecting)) :=
  match h : d.code.toList with
  | [.step (.unpack 0 [2]) 1 1, .step (.call "next_raw" [] [2,3] []) 2 5,
     .step (.pack 0 [2]) 3 3, .step (.pack 1 [0,3]) 4 4, .ret true,
     .step (.pack 0 [2]) 6 6, .ret false] =>
    some ⟨by apply Array.toList_inj.mp; rw [h]; rfl⟩
  | _ => none

private def takeWitness (d : CheckedProc) : Option (PLift (d.code = taking)) :=
  match h : d.code.toList with
  | [.step (.unpack 0 [1,4]) 1 1, .step (.unpack 1 [3]) 2 2,
     .step (.call "take_raw" [] [3,4,5] []) 3 6,
     .step (.pack 2 [5]) 4 4, .step (.pack 1 [3]) 5 5, .ret true,
     .step (.pack 1 [3]) 7 7, .ret false] =>
    some ⟨by apply Array.toList_inj.mp; rw [h]; rfl⟩
  | _ => none

private def accepts (p : Checked) : Bool :=
  (p.findProc? "files_recover").any (startWitness · |>.isSome) &&
  (p.findProc? "recovery_poll").any (selectWitness · |>.isSome) &&
  (p.findProc? "recovery_take").any (takeWitness · |>.isSome) &&
  ["FileScope","FileRecovery","Selected","OpenFile"].all
    (fun n => (Ty.named n []).dropParams p.records == none)

open Lean Elab Command in
run_cmd
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let client ← Vive.Compiler.load (dir / "client.vive")
  unless accepts client do throwError "the linked recovery procedures do not match their witnesses"

private def owned (h : UInt64) : Value := .record [.word h]

/-- Closing the scope moves the same handle into the recovery owner before
any host call. This includes zero and every other representable handle. -/
theorem start_recovery (p : Checked) (d : CheckedProc) (body : d.code = recover)
    (policy : RunPolicy) (mem : Memory) (h : UInt64) :
    Machine.exec p policy 3 ⟨d,0,#[some (owned h),none,none]⟩ [] mem =
      .ok (.returned true #[none,some (owned h),none],mem) := by
  simp [Machine.exec, Machine.advance, body, recover, runOp, liveAt, owned,
    bind, Except.bind, pure, Except.pure] <;> rfl

/-- On a successful host reply, both the recovery owner and key are inside
the one selected value. No separate recovery value survives the transfer. -/
theorem selected_owner (p : Checked) (d : CheckedProc) (body : d.code = selecting)
    (policy : RunPolicy) (mem : Memory) (h k : UInt64) :
    Machine.exec p policy 3 ⟨d,2,#[none,none,some (.word h),some (.word k)]⟩ [] mem =
      .ok (.returned true #[none,some (.record [owned h,.word k]),none,none],mem) := by
  simp [Machine.exec, Machine.advance, body, selecting, runOp, liveAt, owned,
    bind, Except.bind, pure, Except.pure] <;> rfl

theorem selection_refused (p : Checked) (d : CheckedProc) (body : d.code = selecting)
    (policy : RunPolicy) (mem : Memory) (h : UInt64) :
    Machine.exec p policy 2 ⟨d,5,#[none,none,some (.word h),none]⟩ [] mem =
      .ok (.returned false #[some (owned h),none,none,none],mem) := by
  simp [Machine.exec, Machine.advance, body, selecting, runOp, liveAt, owned,
    bind, Except.bind, pure, Except.pure] <;> rfl

/-- The present continuation constructs one owned file and restores exactly
the recovery owner. The key is an ordinary local. -/
theorem result_present (p : Checked) (d : CheckedProc) (body : d.code = taking)
    (policy : RunPolicy) (mem : Memory) (h k fd : UInt64) :
    Machine.exec p policy 3 ⟨d,3,#[none,none,none,some (.word h),some (.word k),some (.word fd)]⟩ [] mem =
      .ok (.returned true #[none,some (owned h),some (owned fd),none,some (.word k),none],mem) := by
  simp [Machine.exec, Machine.advance, body, taking, runOp, liveAt, owned,
    bind, Except.bind, pure, Except.pure] <;> rfl

theorem result_absent (p : Checked) (d : CheckedProc) (body : d.code = taking)
    (policy : RunPolicy) (mem : Memory) (h k : UInt64) :
    Machine.exec p policy 2 ⟨d,6,#[none,none,none,some (.word h),some (.word k),none]⟩ [] mem =
      .ok (.returned false #[none,some (owned h),none,none,some (.word k),none],mem) := by
  simp [Machine.exec, Machine.advance, body, taking, runOp, liveAt, owned,
    bind, Except.bind, pure, Except.pure] <;> rfl

end Vive.Core.LinearResult
#print axioms Vive.Core.LinearResult.start_recovery
#print axioms Vive.Core.LinearResult.selected_owner
#print axioms Vive.Core.LinearResult.selection_refused
#print axioms Vive.Core.LinearResult.result_present
#print axioms Vive.Core.LinearResult.result_absent
