-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Batch.Model
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reserve

namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine
open BufferRepeat.Resize (Reserve provider?)

private def code (reserve : String) : List Instr :=
  [.step (.len 2 1) 1 1,.step (.call reserve [] [0,2] []) 2 4,
   .step (.appendSlice 0 1) 3 4,.ret true,.ret false]

structure Extends (p : Checked) (q : CheckedProc) where
  reserve : Worker p (Adapter.Implementation Reserve p)
  body : Body q (code reserve.name) 1

private def input (r : Request) (cap : Nat) : Slots :=
  #[some (.buffer cap r.items),word r.n.toUInt64]

theorem Extends.executes (h : Extends p q) (r : Request) :
    r.extend.runs p q (h.reserve.cert.cost.fixed+4) := by
  let f := (r.args r.cap r.items).push none
  let s := (r.args r.cap r.items).push (word r.n.toUInt64)
  let t := (r.args r.space.cap r.items).push (word r.n.toUInt64)
  have size : runOp r.policy f r.mem (.len 2 1) = .ok ⟨true,s,r.mem⟩ := rfl
  have site : q.code[1]? = some (.step (.call h.reserve.name [] [0,2] []) 2 4) := h.body.site 1
  have pass : ([0,2].map fun i => s[i]!).toArray = input r r.cap := rfl
  have prepared : Returns p r.policy h.reserve.cert.cost.fixed (Machine.frame h.reserve.proc (input r r.cap))
      r.mem r.space.ok (input r r.space.cap) r.space.mem := by
    have check := h.reserve.cert.executes r.reserve
    simp only [Reserve,Capacity.spec,Capacity.Request.call,Adapter.Call.runs,
      Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero] at check
    exact check
  have tail : Returns p r.policy 2 ⟨q,if r.space.ok then 2 else 4,t⟩ r.space.mem
      r.space.ok (r.args r.space.cap (if r.space.ok then r.items ++ r.copied else r.items)) r.space.mem := by
    cases ok : r.space.ok
    · exact ⟨_,ret (h.body.site 4),rfl⟩
    · have put := r.append (m:=r.space.mem)
        (show liveAt t 1=.ok (Store.slice r.data) from rfl)
        (show liveAt t 0=.ok (.buffer r.space.cap r.items) from rfl) (r.room ok)
      exact ⟨_,(step (h.body.site 2) put).trans (ret (h.body.site 3)),rfl⟩
  have result := h.reserve.call site pass prepared (by change 2 ≤ 2; decide) rfl tail
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant]
  exact result.before (step (h.body.site 0) size)

def extend? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.extend p q) := do
  let w ← Worker.find? p q 1 (provider? p)
  let b ← body? q (code w.name) 1
  let h : Extends p q := ⟨w,b.down⟩
  return ⟨⟨w.cert.cost.fixed+4,0⟩,fun r => by simpa [Adapter.Cost.bound] using h.executes r⟩

end Vive.Core.Reference.Library.Collection.Dense.Batch
