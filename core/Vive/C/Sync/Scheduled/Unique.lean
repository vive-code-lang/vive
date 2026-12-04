-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Ledger

/-! The call-and-reply transcript is determined by the recorded physical events between two host states. It is independent of how a proof decomposes those events into scheduler steps. -/
namespace Vive.C.Sync.Scheduled

open Runtime (Event State)

def note? : Event → Option Note
  | .atomic q r _ => some ⟨q,r⟩
  | .shared .. => none

theorem Ledger.log (given : Ledger text h raw xs k) : raw.filterMap note? = xs := by
  induction given with
  | empty => rfl
  | post _ _ _ ih => simpa [note?] using ih

def recorded (h k : State) := (k.past.reverse.drop h.past.length).filterMap note?

theorem Records.log (ok : Records text h xs k) : recorded h k = xs := by
  obtain ⟨raw,history,ledger⟩ := ok
  simp [recorded,history,ledger.log]

theorem Records.unique (first : Records text h xs k) (second : Records text h ys k) : xs = ys :=
  first.log.symm.trans second.log

end Vive.C.Sync.Scheduled
