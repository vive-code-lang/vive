-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Model

/-! An exhausted drain closes on the spot. With unread elements,
    the failed guard returns the original drain to its caller. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Sized Request)

def finishCode : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (.len 3 2) 2 2,.step (.cmp .eq (.reg 3) (.lit 0)) 3 5,
   .step (.compactClose 1 2) 4 5,.ret true,.step (.pack 0 [2]) 6 6,.ret false]

abbrev Finishes (q : CheckedProc) := Body q finishCode 2

theorem Finishes.executes (h : Finishes q) (x : Sized) : (finish x).runs p q 5 := by
  let r := x.val
  let d := some (drain r.cap r.value)
  let c := some (Value.compact r.cap r.value)
  let n := word r.value.pending.size.toUInt64
  let a := #[d,none,none,none]
  let b := #[none,none,c,none]
  let s := #[none,none,c,n]
  have split_ : runOp r.policy a r.mem (.unpack 0 [2]) = .ok ⟨true,b,r.mem⟩ := rfl
  have count : runOp r.policy b r.mem (.len 3 2) = .ok ⟨true,s,r.mem⟩ := rfl
  have test : runOp r.policy s r.mem (.cmp .eq (.reg 3) (.lit 0)) =
      .ok ⟨r.value.pending.size == 0,s,r.mem⟩ := by
    have same : (r.value.pending.size.toUInt64 == 0) = (r.value.pending.size == 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' x.property]
      rfl
    rw [←same]; rfl
  dsimp only [finish,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  refine ((Returns.before (Returns.before (Returns.before ?_ (step (h.site 2) test))
    (step (h.site 1) count)) (step (h.site 0) split_)))
  cases done : r.value.pending.size == 0
  · let t := #[d,none,none,n]
    have restored : runOp r.policy s r.mem (.pack 0 [2]) = .ok ⟨true,t,r.mem⟩ := rfl
    exact ⟨t,(step (h.site 5) restored).trans (ret (h.site 6)),rfl⟩
  · have no : r.value.unread = [] := by simpa using beq_iff_eq.mp done
    have empty : r.value.close = some r.value.kept := by
      simp [Core.Compaction.close,Core.Compaction.finish,Core.Compaction.contents,no]
    let t := #[none,some (Value.buffer r.cap r.value.kept),none,n]
    have cursor_ : readCompact s 2 = .ok (r.cap,r.value) := rfl
    have closed : runOp r.policy s r.mem (.compactClose 1 2) = .ok ⟨true,t,r.mem⟩ := by
      simp only [runOp,cursor_,empty,bind,Except.bind]
      rfl
    exact ⟨t,(step (h.site 3) closed).trans (ret (h.site 4)),rfl⟩

theorem Finishes.empty (h : Finishes q) (r : Request) (noItems : r.value.pending.size = 0) :
    Returns p r.policy 5 (frame q (pair r.cap r.value)) r.mem true (restored r.cap r.value.kept) r.mem := by
  have done_ := h.executes (p:=p) ⟨r,by rw [noItems]; decide⟩
  simpa only [finish,Adapter.Call.runs,noItems,beq_self_eq_true,↓reduceIte] using done_

def finish? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation finish p q) := do
  let h ← body? q finishCode 2
  return ⟨⟨5,0⟩,Finishes.executes h.down⟩

end Vive.Core.Reference.Library.VectorDrain
