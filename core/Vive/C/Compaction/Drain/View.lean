-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Passing
import Vive.C.Compaction.Into.View

namespace Vive.C.Compaction.Drain
open Scalar (Place)
open Into (dst full)
open Rearrange (s3)
variable {w : Worker} {s : State α} {c : Cursor α}

def Reads (w : Worker) (lookup : Lookup) (s : State α) (cost : Nat) (value : Local α) :=
  ∃ post, w.Completes lookup w.entry s ⟨true,post,cost,[]⟩ ∧ post dst = some value ∧ post resident = s resident

abbrev Measures (w : Worker) (t : Types) := Form w (count t)

theorem Measures.length (f : Measures w t) (live : s resident = some (.cursor c)) :
    Reads w lookup s 7 (.word c.count.toUInt64) := by
  let mid := s.write s3 (.reference resident)
  let post := mid.write dst (.word c.count.toUInt64)
  have arg : mid.loadCursor (.deref s3) = some c := by
    simp [mid,State.loadCursor,State.cursor,show resident ≠ s3 by decide,live]
  refine ⟨post,?_,State.here _,by simp [post,mid,Ne.symm isDst,show resident ≠ s3 by decide]⟩
  have ret : w.Completes lookup "L4" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have a := ret.jump (pc := "L6") f.fetch
  have b := a.jump (pc := "L5") f.fetch
  have d := b.jump (pc := "L3") f.fetch
  have read := d.measure (pc := "L2") f.fetch arg
  have take := read.borrow (pc := "L1") f.fetch
  rw [f.entry]
  exact take.jump f.fetch

private theorem done_ (f : Views lookup w t) (post : State α) :
    w.Completes lookup "L4" post ⟨true,post,3,[]⟩ := by
  have ret : w.Completes lookup "L2" post ⟨true,post,1,[]⟩ := .ret f.form.fetch
  exact (ret.jump (pc := "L5") f.form.fetch).jump f.form.fetch

theorem Views.slice (f : Views lookup w t) (live : s resident = some (.cursor c))
    (bound : c.count < 2^64) (inside : c.read ≤ c.storage.len) :
    Reads w lookup s 11 (.view (full c)) := by
  let mid := s.write s2 (.reference (project Rearrange.a0 1))
  let args := send mid lent
  have here : mid resident = s resident := State.away s (by decide)
  have arg : args Into.resident = some (.cursor c) := by simpa [args,lent,sent,here] using live
  have run_ := f.child.view (lookup := lookup) arg bound inside
  let value := Into.borrowed args c
  let post := receive mid value lent
  have out : post dst = value dst := resumedOut _ _ isDst
  refine ⟨post,?_,out.trans (Into.borrowed_places args c).1,?_⟩
  · have bind := f.args (s := mid) (State.here _)
    have site : w.fetch "L1" = some (.apply_ f.see.worker.name viewArgs "L4" "L6") := f.form.fetch
    have call := Worker.Completes.apply_ site f.see.found bind run_ (done_ f post)
    rw [f.form.entry]
    exact call.borrow f.form.fetch
  · simp [post,receive,lent,pass,Ne.symm isDst,here]

end Vive.C.Compaction.Drain
