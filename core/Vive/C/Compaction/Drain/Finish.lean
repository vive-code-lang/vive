-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Passing
import Vive.C.Compaction.Into.Recovery
import Vive.C.Compaction.Into.View

/-! The recovery helper runs only after the nested count worker reports
zero. Its two-step compact finish returns the backing with length kept. -/
namespace Vive.C.Compaction.Drain
open Into (dst)
variable {s : State α} {c : Cursor α} {w : Worker} {lookup : Lookup}

theorem Cursor.finished (c : Cursor α) (all : c.read = c.storage.len) (le : c.kept ≤ c.read) :
    c.compacted = c.finish := by
  rw [Cursor.compacted_adjacent (.inr all) le]
  unfold Cursor.close Cursor.finish
  rw [show c.storage.len - (c.read - c.kept) = c.kept by omega]

private def localCursor (s : State α) (c : Cursor α) := s.write carried (.cursor c)
private def args (s : State α) (c : Cursor α) := send (localCursor s c) (intoArgs carried s2)
private def checked (s : State α) (c : Cursor α) := Into.delivered (args s c) c (.word c.count.toUInt64)
private def answer (s : State α) (c : Cursor α) := receive (localCursor s c) (checked s c) (intoArgs carried s2)

private theorem fields (s : State α) (c : Cursor α) :
    answer s c carried = some (.cursor c) ∧ answer s c s2 = some (.word c.count.toUInt64) ∧ answer s c dst = s dst := by
  have haveIt := Into.delivered_places (args s c) c (.word c.count.toUInt64)
  refine ⟨(resumed _ _).trans haveIt.1,(resumedOut _ _ (show s2 ≠ carried by decide)).trans haveIt.2.1,?_⟩
  have ne : dst ≠ carried := by decide
  exact (rest _ _ ne (show dst ≠ s2 by decide)).trans (State.away s ne)

private theorem ask (f : Finishes lookup w t) (live : s resident = some (.cursor c))
    (tail : w.Completes lookup (if c.count.toUInt64 = 0 then "L3" else "L5") (answer s c) ⟨yes,post,n,[]⟩) :
    w.Completes lookup w.entry s ⟨yes,post,n+7,[]⟩ := by
  have sent_ : args s c Into.resident = some (.cursor c) := by simp [args,intoArgs,sent,localCursor]
  have run_ := f.measure.length (lookup := lookup) sent_
  have site : w.fetch "L1" = some (.apply_ f.size.worker.name countArgs "L2" "L5") := f.form.fetch
  have next := tail.zero (pc := "L2") f.form.fetch (fields s c).2.1
  have call := Worker.Completes.apply_ site f.size.found (f.counted (s := localCursor s c)) run_ next
  rw [f.form.entry]
  exact call.copy f.form.fetch live

def Recovered (w : Worker) (lookup : Lookup) (s : State α) (b : Buffer α) :=
  ∃ post, w.Completes lookup w.entry s ⟨true,post,14,[]⟩ ∧ post dst = some (.buffer b)

private theorem fetch (f : Finishes lookup w t) (live : s carried = some (.cursor c))
    (model : c.Models cap logical) (all : c.read = c.storage.len) :
    ∃ post, w.Completes lookup "L3" s ⟨true,post,7,[]⟩ ∧ post dst = some (.buffer c.finish) := by
  have n : logical.pending.size = 0 := by rw [← model.unread,all]; omega
  let routes_ := intoArgs carried dst
  have sent_ : send s routes_ Into.resident = some (.cursor c) := (sent s).trans live
  obtain ⟨r,ran,end_,_⟩ := f.recovery.recover f.fin.found f.end_ sent_ model
  rw [show Core.Compaction.Finish.cost logical = 2 by simp only [Core.Compaction.Finish.cost,n,or_true,↓reduceIte]] at ran
  rw [Cursor.finished c all model.order.1] at end_
  let post := receive s r routes_
  have ret : w.Completes lookup "L4" post ⟨true,post,1,[]⟩ := .ret f.form.fetch
  have step : w.fetch "L3" = some (.apply_ f.recover.worker.name recoverArgs "L4" "L4") := f.form.fetch
  exact ⟨post,Worker.Completes.apply_ step f.recover.found f.recovered ran ret,(resumedOut _ _ (by decide)).trans end_⟩

theorem Finishes.complete (f : Finishes lookup w t) (live : s resident = some (.cursor c))
    (model : c.Models cap logical) (all : c.read = c.storage.len) : Recovered w lookup s c.finish := by
  obtain ⟨post,tail,b⟩ := fetch f (fields s c).1 model all
  refine ⟨post,ask (n := 7) f live ?_,b⟩
  simpa [Cursor.count,all] using tail

def Retained (w : Worker) (lookup : Lookup) (s : State α) :=
  ∃ post, w.Completes lookup w.entry s ⟨false,post,9,[]⟩ ∧ post resident = s resident ∧ post dst = s dst

theorem Finishes.retained (f : Finishes lookup w t) (live : s resident = some (.cursor c))
    (pending : c.count ≠ 0) (bound : c.count < 2^64) : Retained w lookup s := by
  let post := (answer s c).write resident (.cursor c)
  have done_ : w.Completes lookup "L6" post ⟨false,post,1,[]⟩ := .ret f.form.fetch
  have tail := done_.copy (pc := "L5") f.form.fetch (fields s c).1
  have ne : c.count.toUInt64 ≠ 0 := by
    intro bad
    have h := Into.word_eq bound
    rw [bad] at h
    exact pending h.symm
  refine ⟨post,ask (n := 2) f live ?_,(State.here _).trans live.symm,(State.away _ isDst).trans (fields s c).2.2⟩
  rw [if_neg ne]
  exact tail

end Vive.C.Compaction.Drain
