-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Passing
import Vive.C.Compaction.Into.Endpoints

/-! The shared endpoint profile covers a direct cursor access as well
    as a worker that copies the cursor to a local and restores it. -/
namespace Vive.C.Compaction.Drain
open Into (dst advanced positionAt)
variable {s : State α} {c : Cursor α} {w : Worker} {lookup : Lookup}

def Delivers (w : Worker) (lookup : Lookup) (s : State α) (ok : Bool) (c : Cursor α) (item : Option (Local α)) :=
  ∃ out, w.Completes lookup w.entry s ⟨ok,out,4,[]⟩ ∧ out resident = some (.cursor c) ∧ out dst = item

theorem delivers (h : Into.Form w t (.take b)) (live : s resident = some (.cursor c))
    (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap) (at_ : c.storage.data (positionAt c b) = some v) :
    Delivers w lookup s true (advanced c b) (some (.item v)) := by
  have out := Into.delivered_places w.locals.isEmpty s (advanced c b) (.item v)
  exact ⟨_,h.take live lt room at_,out.1,out.2.1⟩

theorem exhausted (h : Into.Form w t (.take b)) (live : s resident = some (.cursor c)) (end_ : c.read = c.storage.len) :
    Delivers w lookup s false c (s dst) := by
  have eq := Into.returned_places w.locals.isEmpty live (show resident ≠ Into.tmp by decide)
  exact ⟨_,h.exhausted live end_,eq.trans live,Into.returned_places _ live (by decide)⟩

def Reads (w : Worker) (lookup : Lookup) (s : State α) (cost : Nat) (value : Local α) :=
  ∃ post, w.Completes lookup w.entry s ⟨true,post,cost,[]⟩ ∧ post dst = some value ∧ post resident = s resident

end Vive.C.Compaction.Drain
