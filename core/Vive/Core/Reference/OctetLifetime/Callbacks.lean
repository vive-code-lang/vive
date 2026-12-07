-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Serial
import Vive.Core.Reference.Provider.Environment

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (Certificate Inputs)
open Provider (Invocations)
variable {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ} {args last : Slots}

theorem Replies.supplies (host : Replies p oracle) : Provider.Supplies p oracle (FrameOccupancy.Composition.Supply p.records) :=
  fun name q leaf found native args m state out final ran typed => (host name q leaf found native args m state out final typed ran).1 typed

private theorem written (edits : Provider.Edits d args m n) (packed : (store m).Packed) : Restored m n :=
  ((Inventory.initial packed).preserve (.ofWrites edits.confined)).finished packed

/-- A driver can issue any finite sequence of calls interleaved
    with its own permitted byte writes. A handler can borrow octets
    during its execution and returns its loans on both ordinary exits. -/
theorem callbacks (calls : Invocations p policy oracle d q args m host trace last n final)
    (plan : Covers p) (cert : Certificate src p name supplied) (found : p.findProc? name = some q)
    (answers : Replies p oracle) (init : (store m).Packed) : Restored m n := by
  induction calls with
  | finish edits => exact written edits init
  | call edits _ typed ran _ ih =>
    have sent := written edits init
    have returned := (plan.provider cert found typed (sent.packed init) answers ran).2
    have before := sent.trans returned
    exact before.trans (ih (before.packed init))

theorem others (calls : Invocations p policy oracle d q args m host trace last n final)
    (i : Nat) (ne : i ≠ 0) : last[i]? = args[i]? := by
  induction calls with
  | finish => rfl
  | call _ _ _ _ _ ih => simpa [Ne.symm ne] using ih

end Vive.Core.Reference.OctetLifetime
