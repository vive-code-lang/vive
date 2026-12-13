-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Truncate
import Vive.Core.Reference.Library.Call

/-! Clearing delegates to truncation at zero. The wrapper returns the
    empty allocation and releases the former residents from the front. -/
namespace Vive.Core.Reference.Library.Compaction.Truncate
open Machine
def clear (r : Request) : Adapter.Call :=
  ⟨#[some (.buffer r.cap r.items)],r.mem,r.policy,r.items.size,true,#[some (.buffer r.cap #[])],discard r.mem r.items.toList⟩

private def clearCode (trim : String) : List Instr :=
  [.step (.set 1 (.lit 0)) 1 1,.step (.call trim [] [0,1] []) 2 2,.ret true]

def clear? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation clear p q) := do
  let trim ← Worker.find? p q 1 read?
  let h ← body? q (clearCode trim.name) 1
  return ⟨⟨7,3⟩,fun r => by
    let call := clear r
    let target := args r.cap r.items 0
    let final := args r.cap #[] 0
    have zero : runOp r.policy (entrySlots q call.args) r.mem (.set 1 (.lit 0)) = .ok ⟨true,target,r.mem⟩ := by
      rw [entry_vacant_locals h.down.vacant]; rfl
    have cut : Returns p r.policy (3*r.items.size+4) (frame trim.proc target) r.mem true final call.final :=
      Certificate.truncate trim.cert.down r.cap r.items 0
    have tail : Returns p r.policy 1 ⟨q,2,final⟩ call.final true call.out call.final :=
      ⟨final,ret (h.down.site 2),rfl⟩
    have site : q.code[1]?=some (.step (.call trim.name [] [0,1] []) 2 2) := h.down.site 1
    have pass : ([0,1].map fun i => target[i]!).toArray=target := rfl
    have done := trim.call site pass cut (by change 2≤2; decide) rfl tail
    exact (done.before (step (h.down.site 0) zero)).extend (by change _ ≤ 7+3*r.items.size;omega)⟩
end Vive.Core.Reference.Library.Compaction.Truncate
