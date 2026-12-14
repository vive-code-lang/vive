-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Exhaust

/-! A consuming iterator releases its storage once both endpoints
meet. On an earlier call the caller gets its original iterator back. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def releaseCode := Exhaust.start 9 ++
  [.step (.releaseEmpty 1) 5 6,.ret true,.step (.compactOpen 2 1 (.lit 0)) 7 7,
   Exhaust.repack 7,.ret false,Exhaust.repack 9,.ret false]

abbrev Finalize (q : CheckedProc) := Body q releaseCode 3

def releaseSteps (x : Consuming) := if x.val.value.pending.size = 0 then 6 else 5

theorem Finalize.counted (h : Finalize q) (x : Consuming) : (release x).runs p q (releaseSteps x) := by
  let r := x.val
  have route (fuel) := Exhaust.check (p:=p) (fuel:=fuel) h (h.site 9) r x.property.2
  unfold release
  dsimp only
  change Adapter.Call.runs (if r.value.pending.size = 0 then _ else _) _ _ _
  split <;> dsimp only [Adapter.Call.runs] <;> rw [frame,entry_vacant_locals h.vacant]
  · rename_i done
    rw [releaseSteps,if_pos done]
    let out := #[none,none,none,Exhaust.count r]
    have free : runOp r.policy (Exhaust.ready r true) r.mem (.releaseEmpty 1) =
        .ok ⟨true,out,{r.mem with held := r.mem.held - r.cap}⟩ := by
      simp only [Exhaust.ready,↓reduceIte,show r.value.kept = #[] from x.property.1]
      rfl
    have start := route 2
    rw [beq_iff_eq.mpr done] at start
    exact ⟨out,start.trans ((step (h.site 4) free).trans (ret (h.site 5))),rfl⟩
  · rename_i pending
    rw [releaseSteps,if_neg pending]
    have start := route 1
    rw [beq_eq_false_iff_ne.mpr pending] at start
    exact ⟨_,start.trans (ret (h.site 10)),rfl⟩

theorem Finalize.executes (h : Finalize q) (x : Consuming) : (release x).runs p q 6 := by
  apply Returns.extend (h.counted x)
  unfold releaseSteps
  split <;> omega

def release? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation release p q) := do
  let cert ← body? q releaseCode 3
  return ⟨⟨6,0⟩,fun x => by simpa [Adapter.Cost.bound] using Finalize.executes cert.down x⟩

end Vive.Core.Reference.Library.VectorInto
