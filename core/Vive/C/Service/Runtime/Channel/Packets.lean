-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Channel

/-!
# The exact pending suffix of the observed FIFO

While the receiver is live, the unconsumed suffix is either empty
or the unique pending word. Closing the receiver can discard this
word. The receive count always fits in size_t.
-/
namespace Vive.C.Service.Runtime

namespace Queue
variable {q : Queue}

def packet (q : Queue) := if q.full then [q.pending] else []

structure Valid (q : Queue) : Prop where
  journal : q.journal.Valid
  used : q.received ≤ q.journal.sent.length
  capacity : q.journal.sent.length ≤ q.received+1
  receiver : q.full → q.rx
  suffix : q.rx → q.journal.sent.drop q.received = q.packet

theorem initially (tx rx : Bool) : Valid {tx,rx} := by
  constructor <;> simp [Journal.Valid,packet]

theorem Valid.fits (ok : q.Valid) : q.received+1 < 2^64 := by
  obtain ⟨issued,reserved⟩ := ok.journal
  have used := ok.used
  have high : Journal.limit+1 < 2^64 := by decide
  omega

theorem Valid.empty (ok : q.Valid) (live : q.rx) (vacant : q.full = false) :
    q.journal.sent.length = q.received := by
  have len := congrArg List.length (ok.suffix live)
  simp [packet,vacant] at len
  have used := ok.used
  omega

theorem Valid.held (ok : q.Valid) (full : q.full) : q.journal.sent.drop q.received = [q.pending] := by
  simpa [packet,full] using ok.suffix (ok.receiver full)

theorem Valid.size (ok : q.Valid) (full : q.full) : q.journal.sent.length = q.received+1 := by
  have len := congrArg List.length (ok.held full)
  simp at len
  omega

theorem Valid.next (ok : q.Valid) (full : q.full) : q.journal.sent[q.received]? = some q.pending := by
  simpa using congrArg List.head? (ok.held full)

theorem Valid.append (ok : q.Valid) (live : q.rx) (vacant : q.full = false)
    (run : q.journal.record alloc v = .ok log) :
    Valid {q with full := true,pending := v,journal := log} := by
  have issued := ok.empty live vacant
  have sent := Journal.appended run
  refine ⟨Journal.valid_record ok.journal run,?_,?_,fun _ => live,?_⟩
  · simp [sent,issued]
  · simp [sent,issued]
  · intro _
    simp [packet,sent,←issued]

theorem Valid.consume (ok : q.Valid) (full : q.full) :
    Valid {q with full := false,received := (q.received+1)%2^64} := by
  have size := ok.size full
  have fit := Nat.mod_eq_of_lt ok.fits
  rw [fit,←size]
  refine ⟨ok.journal,Nat.le_refl _,Nat.le_succ _,?_,?_⟩ <;> simp [packet]

theorem Valid.shut_tx (ok : q.Valid) : Valid {q with tx := false} :=
  ⟨ok.journal,ok.used,ok.capacity,ok.receiver,ok.suffix⟩

theorem Valid.shut_rx (ok : q.Valid) : Valid {q with rx := false,full := false} :=
  ⟨ok.journal,ok.used,ok.capacity,by simp,by simp⟩

end Queue

end Vive.C.Service.Runtime
