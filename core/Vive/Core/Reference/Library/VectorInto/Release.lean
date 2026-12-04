-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! A consuming iterator releases its storage once both endpoints
meet. On an earlier call the caller gets its original iterator back. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def releaseCode : List Instr :=
  [.step (.unpack 0 [3]) 1 1,.step (.len 4 3) 2 2,.step (.cmp .eq (.reg 4) (.lit 0)) 3 6,
   .step (.compactClose 2 3) 4 6,.step (.releaseEmpty 2) 8 5,.step (.compactOpen 3 2 (.lit 0)) 6 6,
   .step (.pack 0 [3]) 7 7,.ret false,.ret true]

abbrev Finalize (q : CheckedProc) := Body q releaseCode 4

private theorem empty (x : Consuming) (exhausted : x.val.value.pending.size = 0) :
    x.val.value.close = some #[] := by
  have no : x.val.value.unread = [] := by simpa using exhausted
  simp [Core.Compaction.close,Core.Compaction.finish,Core.Compaction.contents,no,x.property.1]

private theorem count (x : Consuming) :
    (x.val.value.pending.size.toUInt64 == 0) = decide (x.val.value.pending.size = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.property.2]
  rfl

def releaseSteps (x : Consuming) := if x.val.value.pending.size = 0 then 6 else 5

theorem Finalize.counted (h : Finalize q) (x : Consuming) : (release x).runs p q (releaseSteps x) := by
  let r := x.val
  let d := some (iterator r.cap r.value)
  let c := some (Value.compact r.cap r.value)
  let n := word r.value.pending.size.toUInt64
  let s := #[d,none,none,none,none]
  let t := #[none,none,none,c,none]
  let u := #[none,none,none,c,n]
  have split_ : runOp r.policy s r.mem (.unpack 0 [3]) = .ok ⟨true,t,r.mem⟩ := rfl
  have size : runOp r.policy t r.mem (.len 4 3) = .ok ⟨true,u,r.mem⟩ := rfl
  have test : runOp r.policy u r.mem (.cmp .eq (.reg 4) (.lit 0)) =
      .ok ⟨decide (r.value.pending.size = 0),u,r.mem⟩ := by
    rw [←count x]; rfl
  have measured (k : Nat) : run p r.policy q r.mem (k+3) 0 s = run p r.policy q r.mem k (if r.value.pending.size = 0 then 3 else 6) u := by
    simpa only [decide_eq_true_eq,↓reduceIte] using
      (step (n := k+2) (p := p) (h.site 0) split_).trans ((step (h.site 1) size).trans (step (h.site 2) test))
  unfold release
  dsimp only
  change Adapter.Call.runs (if r.value.pending.size = 0 then _ else _) _ _ _
  split
  · rename_i done
    let b := #[none,none,some (Value.buffer r.cap #[]),none,n]
    let out := #[none,none,none,none,n]
    have close : runOp r.policy u r.mem (.compactClose 2 3) = .ok ⟨true,b,r.mem⟩ := by
      rw [runOp,show readCompact u 3 = .ok (r.cap,r.value) from rfl]
      simp only [bind,Except.bind,show r.value.close = some #[] from empty x done]
      rfl
    have free : runOp r.policy b r.mem (.releaseEmpty 2) = .ok ⟨true,out,{r.mem with held := r.mem.held - r.cap}⟩ := rfl
    have measured := measured 3
    rw [if_pos done] at measured
    rw [releaseSteps,if_pos done]
    dsimp only [Adapter.Call.runs]
    rw [frame,entry_vacant_locals h.vacant]
    exact ⟨out,measured.trans ((step (h.site 3) close).trans ((step (h.site 4) free).trans (ret (h.site 8)))),rfl⟩
  · rename_i pending
    let out := #[d,none,none,none,n]
    have pack : runOp r.policy u r.mem (.pack 0 [3]) = .ok ⟨true,out,r.mem⟩ := rfl
    have measured := measured 2
    rw [if_neg pending] at measured
    rw [releaseSteps,if_neg pending]
    dsimp only [Adapter.Call.runs]
    rw [frame,entry_vacant_locals h.vacant]
    exact ⟨out,measured.trans ((step (h.site 6) pack).trans (ret (h.site 7))),rfl⟩

theorem Finalize.executes (h : Finalize q) (x : Consuming) : (release x).runs p q 6 := by
  apply Returns.extend (h.counted x)
  unfold releaseSteps
  split <;> omega

def release? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation release p q) := do
  let cert ← body? q releaseCode 4
  return ⟨⟨6,0⟩,fun x => by simpa [Adapter.Cost.bound] using Finalize.executes cert.down x⟩

end Vive.Core.Reference.Library.VectorInto
