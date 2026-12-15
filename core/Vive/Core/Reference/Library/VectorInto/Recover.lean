-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Endpoints
import Vive.Core.Reference.Library.Call

/-! Recovery unpacks the cursor and invokes the checked finish helper.
The caller receives the complete sequence in its second formal. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def recoverCode (finish : ProcInstance) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (callOp finish [2,1]) 2 2,.ret true]

structure Recovery (p : Checked) (q : CheckedProc) where
  finish : Worker p (fun v => PLift (Library.Compaction.Finish.Certificate v))
  body : Body q (recoverCode finish.target) 1

def Recovery.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Recovery p q) := do
  let finish ← Worker.find? p q 1 Library.Compaction.Finish.certify?
  let body ← body? q (recoverCode finish.target) 1
  return ⟨finish,body.down⟩

theorem Recovery.counted (h : Recovery p q) (r : Request) : (remaining r).runs p q (Core.Compaction.Finish.cost r.value + 3) := by
  let cost := Core.Compaction.Finish.cost r.value
  let values := Library.Compaction.Finish.args r.cap r.value
  let out := Library.Compaction.Finish.output r.cap r.value.finish
  have callee := Library.Compaction.Finish.Certificate.exact (cap := r.cap) (m := r.mem) (p := p)
    (policy := r.policy) h.finish.cert.down r.value cost
  rw [if_pos (Nat.le_refl _)] at callee
  have called : Returns p r.policy cost (frame h.finish.proc values) r.mem true out r.mem := ⟨out,callee,rfl⟩
  let s := opened r.cap r.value
  have rest : Returns p r.policy 1 ⟨q,2,out⟩ r.mem true (remaining r).out r.mem := ⟨_,ret (h.body.site 2),rfl⟩
  have middle : Returns p r.policy (cost+1+1) ⟨q,1,s⟩ r.mem true (remaining r).out r.mem :=
    h.finish.call (h.body.site 1) rfl called (by change 2 ≤ 3; decide) rfl rest
  have all := middle.before (step (h.body.site 0) (unpack (cap := r.cap) (c := r.value)))
  dsimp only [Adapter.Call.runs,remaining]
  rw [frame,entry_vacant_locals h.body.vacant]
  exact all

theorem Recovery.executes (h : Recovery p q) (r : Request) : (remaining r).runs p q (7 + 2*r.value.unread.length) := by
  apply Returns.extend (h.counted r)
  simp only [Core.Compaction.Finish.cost,Core.Compaction.pending_size]
  split <;> omega

def recover? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation remaining p q) := do
  let cert ← Recovery.read? p q
  return ⟨⟨7,2⟩,cert.executes⟩

end Vive.Core.Reference.Library.VectorInto
