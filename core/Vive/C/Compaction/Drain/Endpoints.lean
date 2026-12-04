-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Passing
import Vive.C.Compaction.Into.Endpoints

/-! The physical helper mutates the projected iterator. Both return
edges copy its cursor back into the outer record. -/
namespace Vive.C.Compaction.Drain
open Into (dst advanced positionAt)
variable {s : State α} {c d : Cursor α} {w : Worker} {lookup : Lookup}

def loaded (s : State α) (c : Cursor α) := s.write inner (.cursor c)
def initial (s : State α) (c : Cursor α) := send (loaded s c) (intoArgs inner dst)

private theorem arg (s : State α) (c : Cursor α) : initial s c Into.resident = some (.cursor c) := by
  simp [initial,intoArgs,sent,loaded]

private theorem item (s : State α) (c : Cursor α) : initial s c dst = s dst := by
  simp [initial,intoArgs,sentOut _ isInner,loaded,isItem]

def Delivers (w : Worker) (lookup : Lookup) (s : State α) (ok : Bool) (c : Cursor α) (item : Option (Local α)) :=
  ∃ out, w.Completes lookup w.entry s ⟨ok,out,8,[]⟩ ∧ out resident = some (.cursor c) ∧ out dst = item

private theorem store (h : Takes lookup w t b) (live : s inner = some (.cursor c)) (ok : Bool) :
    w.Completes lookup (if ok then "L2" else "L4") s ⟨ok,s.write resident (.cursor c),2,[]⟩ := by
  let post := s.write resident (.cursor c)
  cases ok
  · have done_ : w.Completes lookup "L5" post ⟨false,post,1,[]⟩ := .ret h.form.fetch
    exact done_.copy (pc := "L4") h.form.fetch live
  · have done_ : w.Completes lookup "L3" post ⟨true,post,1,[]⟩ := .ret h.form.fetch
    exact done_.copy (pc := "L2") h.form.fetch live

private theorem forwarded (h : Takes lookup w t b) (live : s resident = some (.cursor c))
    (child : h.next.worker.Completes lookup h.next.worker.entry (initial s c) ⟨ok,post,4,[]⟩)
    (ready : post Into.resident = some (.cursor d)) (result : post dst = item_) :
    Delivers w lookup s ok d item_ := by
  let mid := loaded s c
  let after := receive mid post (intoArgs inner dst)
  have reply : after inner = some (.cursor d) := by simpa [after,intoArgs,resumed] using ready
  let out := after.write resident (.cursor d)
  refine ⟨out,?_,State.here _,?_⟩
  · have site : w.fetch "L1" = some (.apply_ h.next.worker.name nextArgs "L2" "L4") := h.form.fetch
    have call := Worker.Completes.apply_ site h.next.found (h.args (s := mid)) child (store h reply ok)
    rw [h.form.entry]
    exact call.copy h.form.fetch live
  · simpa [out,isDst,after,intoArgs,resumedOut _ _ isItem] using result

theorem Takes.delivers (h : Takes lookup w t b) (live : s resident = some (.cursor c))
    (lt : c.read < c.storage.len) (room : c.storage.len ≤ c.storage.cap) (at_ : c.storage.data (positionAt c b) = some v) :
    Delivers w lookup s true (advanced c b) (some (.item v)) := by
  have run_ := h.child.take (lookup := lookup) (arg s c) lt room at_
  have out := Into.delivered_places (initial s c) (advanced c b) (.item v)
  exact forwarded h live run_ out.1 out.2.1

theorem Takes.exhausted (h : Takes lookup w t b) (live : s resident = some (.cursor c)) (end_ : c.read = c.storage.len) :
    Delivers w lookup s false c (s dst) := by
  have run_ := h.child.exhausted (lookup := lookup) (arg s c) end_
  have out := Into.returned_places (arg s c) (show dst ≠ Into.tmp by decide)
  exact forwarded h live run_ (State.here _) (out.trans (item s c))

end Vive.C.Compaction.Drain
