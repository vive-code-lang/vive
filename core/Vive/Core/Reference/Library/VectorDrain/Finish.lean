-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Model
import Vive.Core.Reference.Library.VectorInto.Exhaust

/-! An exhausted drain closes on the spot. With unread elements,
    the failed guard returns the original drain to its caller. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Sized Request)
open VectorInto.Exhaust (start repack check)

def finishCode := start 5 ++ [.ret true,repack 5,.ret false]
abbrev Finishes (q : CheckedProc) := Body q finishCode 2

theorem Finishes.executes (h : Finishes q) (x : Sized) : (finish x).runs p q 5 := by
  have route := check (p:=p) (fuel:=1) h (h.site 5) x.val x.property
  dsimp only [finish,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  cases ok : x.val.value.pending.size == 0 <;> rw [ok] at route
  · exact ⟨_,route.trans (ret (h.site 6)),rfl⟩
  · exact ⟨_,route.trans (ret (h.site 4)),rfl⟩

theorem Finishes.empty (h : Finishes q) (r : Request) (noItems : r.value.pending.size = 0) :
    Returns p r.policy 5 (frame q (pair r.cap r.value)) r.mem true (restored r.cap r.value.kept) r.mem := by
  have done_ := h.executes (p:=p) ⟨r,by rw [noItems]; decide⟩
  simpa only [finish,Adapter.Call.runs,noItems,beq_self_eq_true,↓reduceIte] using done_

def finish? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation finish p q) := do
  let h ← body? q finishCode 2
  return ⟨⟨5,0⟩,Finishes.executes h.down⟩

end Vive.Core.Reference.Library.VectorDrain
