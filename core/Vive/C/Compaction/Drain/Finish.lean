-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Passing
import Vive.C.Compaction.Into.View

/-! Empty finish returns the original allocation with its kept prefix.
    Refusal restores the cursor without writing the result slot. -/
namespace Vive.C.Compaction.Drain
open Into (dst)
open Rearrange (s3)
variable {s : State α} {c : Cursor α} {w : Worker} {lookup : Lookup}

private def counted (s : State α) (c : Cursor α) := (s.write s2 (.cursor c)).write s3 (.word c.count.toUInt64)
private theorem held (s : State α) (c : Cursor α) : counted s c s2 = some (.cursor c) := by
  simp [counted,show s2 ≠ s3 by decide]

private theorem checked (f : Form w (finish t)) (live : s resident = some (.cursor c))
    (rest : w.Completes lookup (if c.count.toUInt64 = 0 then "L3" else "L5") (counted s c) post) :
    w.Completes lookup w.entry s (post.after 3 []) := by
  have test := rest.zero (pc:="L2") f.fetch (State.here _)
  have at_ : (s.write s2 (.cursor c)).loadCursor s2 = some c := by simp [State.loadCursor,State.cursor,s2,Into.tmp]
  have size := test.measure (pc:="L1") f.fetch at_
  rw [f.entry]
  exact size.copy f.fetch live

def Recovered (w : Worker) (lookup : Lookup) (s : State α) (b : Buffer α) :=
  ∃ post, w.Completes lookup w.entry s ⟨true,post,5,[]⟩ ∧ post dst = some (.buffer b)

theorem complete (f : Form w (finish t)) (live : s resident = some (.cursor c))
    (model : c.Models cap logical) (all : c.read = c.storage.len) : Recovered w lookup s c.finish := by
  have same : c.close = c.finish := by
    have := model.order
    unfold Cursor.close Cursor.finish
    rw [show c.storage.len - (c.read - c.kept) = c.kept by omega]
  let post := (counted s c).write dst (.buffer c.finish)
  have closed : closeBlock.apply (counted s c) = some ("L4",post) := by
    simp [post,closeBlock,Block.apply,Transfer.inputs,State.cursor,held,Block.run,
      Move.accepts,guard,NativeCall.apply,all,same,Reply.success,Transfer.write]
  have ret : w.Completes lookup "L4" post ⟨true,post,1,[]⟩ := .ret f.fetch
  have tail := ret.transfer (pc:="L3") f.fetch closed
  refine ⟨post,checked f live (post:=⟨true,post,2,[]⟩) ?_,State.here _⟩
  simpa [Cursor.count,all] using tail

def Retained (w : Worker) (lookup : Lookup) (s : State α) :=
  ∃ post, w.Completes lookup w.entry s ⟨false,post,5,[]⟩ ∧ post resident = s resident ∧ post dst = s dst

theorem retained (f : Form w (finish t)) (live : s resident = some (.cursor c))
    (pending : c.count ≠ 0) (bound : c.count < 2^64) : Retained w lookup s := by
  let post := (counted s c).write resident (.cursor c)
  have ret : w.Completes lookup "L6" post ⟨false,post,1,[]⟩ := .ret f.fetch
  have tail := ret.copy (pc:="L5") f.fetch (held s c)
  have ne : c.count.toUInt64 ≠ 0 := fun h => pending ((Into.word_eq bound).symm.trans (congrArg UInt64.toNat h))
  refine ⟨post,checked f live (post:=⟨false,post,2,[]⟩) ?_,(State.here _).trans live.symm,?_⟩
  · rw [if_neg ne]; exact tail
  · simp [post,counted,show dst ≠ resident by decide,show dst ≠ s2 by decide,show dst ≠ s3 by decide]

end Vive.C.Compaction.Drain
