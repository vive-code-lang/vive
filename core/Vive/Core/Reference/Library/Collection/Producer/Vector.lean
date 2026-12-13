-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Producer.Model

/-! Follow the selected growth and truncation workers. Both paths
    publish the exact retained residents and remaining count. -/
namespace Vive.Core.Reference.Library.Collection.Producer.Dense
open Machine BufferRepeat Library.Compaction

def code (reserve trim : String) : List Instr :=
  [.step (.len 4 0) 1 1,.step (.cmp .lt (.reg 4) (.reg 1)) 2 5,
   .step (.bin .sub 5 (.reg 1) (.reg 4)) 3 3,.step (.call reserve [] [0,5] []) 4 11,.jump 8,
   .step (.set 5 (.lit 0)) 6 6,.step (.cmp .eq (.reg 4) (.reg 1)) 8 7,
   .step (.call trim [] [0,1] []) 8 11,.step (.set 3 (.reg 5)) 9 9,
   .step (.pack 2 [0,5]) 10 10,.ret true,.ret false]

structure Opens (p : Checked) (q : CheckedProc) where
  reserve : Library.Worker p (Adapter.Implementation Resize.Reserve p)
  trim : Library.Worker p (fun q => PLift (Truncate.Certificate q))
  body : Body q (code reserve.name trim.name) 2
def work (r : Request) (v : Value) (left : UInt64) : Slots :=
  #[some v,word r.stop,none,none,word r.live.size.toUInt64,word left]
def Opens.fixed (h : Opens p q) := max 12 (8+h.reserve.cert.cost.fixed)
def Opens.Executes (h : Opens p q) (r : Request) :=
  (spec false r).runs p q (h.fixed + 3*units r)

theorem Opens.start (h : Opens p q) (r : Request) :
    run p r.policy q r.mem (fuel+3) 0 (entrySlots q (before r false)) =
      run p r.policy q r.mem fuel (if r.live.size < r.stop.toNat then 3 else 6)
        (work r (initial r) (quota r)) := by
  let f := before r false ++ #[none,none]
  let measured := f.set! 4 (word r.live.size.toUInt64)
  have len : runOp r.policy f r.mem (.len 4 0) = .ok ⟨true,measured,r.mem⟩ := rfl
  have test : runOp r.policy measured r.mem (.cmp .lt (.reg 4) (.reg 1)) =
      .ok ⟨decide (r.live.size < r.stop.toNat),measured,r.mem⟩ := by
    rw [show decide (r.live.size < r.stop.toNat) = decide (r.live.size.toUInt64 < r.stop) by
      simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' (fits r)]]
    rfl
  rw [entry_vacant_locals h.body.vacant]
  change run p r.policy q r.mem (fuel+3) 0 f = _
  rw [step (h.body.site 0) len,if_pos rfl,step (h.body.site 1) test]
  by_cases grow : r.live.size < r.stop.toNat
  · have sub : runOp r.policy measured r.mem (.bin .sub 5 (.reg 1) (.reg 4)) =
        .ok ⟨true,work r (initial r) (quota r),r.mem⟩ := by
      rw [quota,Resize.difference r (Nat.le_of_lt grow)]; rfl
    rw [if_pos (decide_eq_true grow),if_pos grow,step (h.body.site 2) sub]; rfl
  · have zero : quota r = 0 := by simp [quota,Resize.added,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt grow)]
    have put : runOp r.policy measured r.mem (.set 5 (.lit 0)) =
        .ok ⟨true,work r (initial r) (quota r),r.mem⟩ := by rw [zero]; rfl
    simp only [decide_eq_false grow,Bool.false_eq_true,grow,↓reduceIte]
    exact step (h.body.site 5) put

theorem Opens.publish (h : Opens p q) (r : Request) (v : Value) (left : UInt64) (m : Memory) :
    Returns p r.policy 3 ⟨q,8,work r v left⟩ m true (pending r false v left) m := by
  let s := work r v left
  let copied := s.set! 3 (word left)
  let done := pending r false v left ++ #[word r.live.size.toUInt64,none]
  have set : runOp r.policy s m (.set 3 (.reg 5)) = .ok ⟨true,copied,m⟩ := rfl
  have pack : runOp r.policy copied m (.pack 2 [0,5]) = .ok ⟨true,done,m⟩ := rfl
  exact ⟨done,(step (h.body.site 8) set).trans ((step (h.body.site 9) pack).trans (ret (h.body.site 10))),rfl⟩

theorem Opens.grow (h : Opens p q) (r : Request) (big : r.live.size < r.stop.toNat) :
    h.Executes r := by
  unfold Executes spec Opening.spec Opening.call Opening.after opening
  rw [prepare,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt big))]
  generalize ticket : Resize.ticket false r = offer
  obtain ⟨ok,after⟩ := offer
  let cap := if ok then Resize.capacity false r else r.cap
  let initial_ := work r (initial r) (quota r)
  let owner := Value.buffer cap r.live
  let ready := work r owner (quota r)
  let out := if ok then pending r false owner (quota r) else before r false
  have pass : ([0,5].map fun i => initial_[i]!).toArray = Resize.reserveArgs r r.cap := rfl
  have site : q.code[3]? = some (.step (.call h.reserve.name [] [0,5] []) 4 11) := h.body.site 3
  have post : Returns p r.policy 4 ⟨q,if ok then 4 else 11,ready⟩ after ok out after := by
    cases ok
    · exact ⟨ready,ret (h.body.site 11),rfl⟩
    · exact (h.publish r owner (quota r) after).before (jump (h.body.site 4))
  have grant := Resize.reserved h.reserve.cert r (Nat.le_of_lt big) ticket
  have done := h.reserve.call site pass grant (Nat.le_refl 2) rfl post
  have pre := h.start (fuel:=h.reserve.cert.cost.fixed+1+4) r
  rw [if_pos big] at pre
  exact (done.before pre).extend (by unfold fixed; omega)


theorem Opens.shrink (h : Opens p q) (r : Request) (le : r.stop.toNat ≤ r.live.size) :
    h.Executes r := by
  let s := work r (initial r) 0
  let done := prepare r
  have test : runOp r.policy s r.mem (.cmp .eq (.reg 4) (.reg 1)) =
      .ok ⟨decide (r.stop.toNat=r.live.size),s,r.mem⟩ := by
    have eq : (r.live.size.toUInt64 == r.stop) = decide (r.stop.toNat=r.live.size) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (fits r)]
      exact eq_comm
    rw [←eq]; rfl
  have post : Returns p r.policy (3*units r+8)
      ⟨q,if decide (r.stop.toNat=r.live.size) then 8 else 7,s⟩ r.mem done.ok (spec false r).out done.mem := by
    by_cases e : r.stop.toNat=r.live.size
    · simp only [if_pos (decide_eq_true e),done,spec,Opening.spec,Opening.call,Opening.after,opening,same r e,↓reduceIte]
      exact (h.publish r (initial r) 0 r.mem).extend (by omega)
    · have lt : r.stop.toNat < r.live.size := Nat.lt_of_le_of_ne le e
      simp only [decide_eq_false e,Bool.false_eq_true,done,spec,Opening.spec,Opening.call,Opening.after,opening,prepare,lt,↓reduceIte]
      let v := Value.buffer r.cap (Truncate.kept r.live r.stop)
      let after := Truncate.discard r.mem (r.live.toList.drop r.stop.toNat)
      have site : q.code[7]? = some (.step (.call h.trim.name [] [0,1] []) 8 11) := h.body.site 7
      have pass : ([0,1].map fun i => s[i]!).toArray = Truncate.args r.cap r.live r.stop := rfl
      have cut := Truncate.Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem)
        h.trim.cert.down r.cap r.live r.stop
      exact h.trim.call site pass cut (Nat.le_refl 2) rfl (h.publish r v 0 after)
  have pre := h.start (fuel:=3*units r+9) r
  have zero : quota r = 0 := by simp [quota,Resize.added,Nat.sub_eq_zero_of_le le]
  rw [if_neg (Nat.not_lt_of_ge le),zero] at pre
  exact ((post.before (step (h.body.site 6) test)).before pre).extend (by unfold fixed; omega)

def open? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (spec false) p q) := do
  let reserve ← Library.Worker.find? p q 3 (Resize.provider? p)
  let trim ← Library.Worker.find? p q 7 Truncate.read?
  let found ← body? q (code reserve.name trim.name) 2
  let h : Opens p q := ⟨reserve,trim,found.down⟩
  return ⟨⟨h.fixed,3⟩,fun r => by
    by_cases big : r.live.size < r.stop.toNat
    · exact h.grow r big
    · exact h.shrink r (Nat.le_of_not_gt big)⟩
end Vive.Core.Reference.Library.Collection.Producer.Dense
