-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Growth

/-! Check the selected growth worker and raw reservation. Existing
    spare capacity bypasses allocation. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine WordVector.Capacity

def roomCode (grow : String) : List Instr :=
  [.step (.len 2 0) 1 1,.step (.capacity 3 0) 2 2,.step (.cmp .le (.reg 3) (.reg 2)) 3 5,
   .step (.call grow [] [3,1] []) 4 6,.step (.reserve 0 (.reg 1)) 5 6,.ret true,.ret false]

structure RoomWorker (p : Checked) (q : CheckedProc) where
  grow : Worker p (fun q => PLift (Growth.Certificate q))
  code : Body q (roomCode grow.name) 3

def RoomWorker.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (RoomWorker p q) := do
  let grow ← Worker.find? p q 3 Growth.certify?
  let code ← body? q (roomCode grow.name) 3
  return ⟨grow,code.down⟩

def owner (r : Request) (cap : Nat) := #[some (Value.buffer cap r.items)]
private def working (r : Request) (cap : Nat) (next : Option Value := none) :=
  #[some (.buffer cap r.items),next,word r.items.size.toUInt64,word r.cap.toUInt64]

private theorem RoomWorker.enter (h : RoomWorker p q) (r : Request) :
    run p r.policy q r.mem (fuel+3) 0 (entrySlots q (owner r r.cap)) =
      run p r.policy q r.mem fuel (if r.items.size<r.cap then 5 else 3) (working r r.cap) := by
  let first : Slots := #[some (.buffer r.cap r.items),none,none,none]
  let len := first.set! 2 (word r.items.size.toUInt64)
  let ready := working r r.cap
  have measure : runOp r.policy first r.mem (.len 2 0) =.ok ⟨true,len,r.mem⟩ := rfl
  have cap : runOp r.policy len r.mem (.capacity 3 0) =.ok ⟨true,ready,r.mem⟩ := rfl
  have full : runOp r.policy ready r.mem (.cmp .le (.reg 3) (.reg 2)) =
      .ok ⟨decide (r.cap≤r.items.size),ready,r.mem⟩ := by
    rw [show decide (r.cap≤r.items.size) = decide (r.cap.toUInt64≤r.items.size.toUInt64) by
      simp [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' r.fit,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt r.valid r.fit)]];rfl
  rw [entry_vacant_locals h.code.vacant]
  change run p r.policy q r.mem (fuel+3) 0 first = _
  rw [step (h.code.site 0) measure,if_pos rfl,step (h.code.site 1) cap,if_pos rfl,step (h.code.site 2) full]
  by_cases spare : r.items.size<r.cap <;> simp [spare,ready,Nat.le_of_not_gt,Nat.not_le_of_gt]

private theorem allocate (r : Request) (fit : fits r.cap) (award : ticket r=(ok,m)) :
    runOp r.policy (working r r.cap (word (growth r.cap).toUInt64)) r.mem (.reserve 0 (.reg 1)) =
      .ok ⟨ok,working r (if ok then growth r.cap else r.cap) (word (growth r.cap).toUInt64),m⟩ := by
  let start := working r r.cap (word (growth r.cap).toUInt64)
  have vec : liveAt start 0=.ok (.buffer r.cap r.items) := rfl
  have target : readArg start (.reg 1)=.ok (growth r.cap).toUInt64 := rfl
  have size : (growth r.cap).toUInt64.toNat=growth r.cap := UInt64.toNat_ofNat_of_lt' (of_decide_eq_true fit)
  change runOp r.policy start r.mem _ = _
  unfold ticket at award
  simp only [runOp,vec,target,size,Value.growth,Nat.not_le.mpr (larger r.cap),award,↓reduceIte,
    bind,Except.bind,pure,Except.pure]
  cases ok <;> rfl

theorem RoomWorker.executes (h : RoomWorker p q) (r : Request) :
    Returns p r.policy 11 (frame q (owner r r.cap)) r.mem (room r).ok (owner r (room r).cap) (room r).mem := by
  let start := working r r.cap
  have pre := h.enter (fuel:=8) r
  by_cases spare : r.items.size < r.cap
  · rw [room,if_pos spare]
    rw [if_pos spare] at pre
    exact ⟨start,pre.trans (ret (h.code.site 5)),rfl⟩
  rw [if_neg spare] at pre
  let ready := working r r.cap (if fits r.cap then word (growth r.cap).toUInt64 else none)
  have site : q.code[3]?=some (.step (.call h.grow.name [] [3,1] []) 4 6) := h.code.site 3
  have callee := Growth.Certificate.chooses (p:=p) (policy:=r.policy) (m:=r.mem) h.grow.cert.down r.fit
  have pass : ([3,1].map fun i => start[i]!).toArray=Growth.args r.cap := rfl
  have tail : Returns p r.policy 2 ⟨q,if fits r.cap then 4 else 6,ready⟩ r.mem
      (room r).ok (owner r (room r).cap) (room r).mem := by
    by_cases fit : fits r.cap <;> simp only [ready,room,spare,fit,↓reduceIte]
    · generalize reply : ticket r = a
      obtain ⟨ok,m⟩ := a
      have put := allocate r fit reply
      cases ok
      · exact ⟨_,(step (h.code.site 4) put).trans (ret (h.code.site 6)),rfl⟩
      · exact ⟨_,(step (h.code.site 4) put).trans (ret (h.code.site 5)),rfl⟩
    · exact ⟨start,ret (h.code.site 6),rfl⟩
  exact (h.grow.call site pass callee (by change 2≤2;decide) rfl tail).before pre
end Vive.Core.Reference.Library.Collection.Dense.Insert
