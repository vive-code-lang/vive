-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Write.Code

/-! Narrow the fresh destination region before copying. Restore its
    full parent descriptor to reclaim it on the caller's return. -/
namespace Vive.Core.Reference.Library.ByteCopy.Write
open Machine

def width_ (r : Request) := word r.width.toUInt64
def parent (r : Request) := Loan.view r.mem r.old
def sent (r : Request) := work r r.live (width_ r) none (Bytes.view (parent r))
def received (r : Request) := work r r.live (width_ r) (width_ r) (Bytes.view (parent r))
def returned (r : Request) := work r r.result (width_ r) (width_ r) (Bytes.view (parent r))

private theorem prefSet (h : Prefix front full) (i : Nat) (v : Option Value) :
    Prefix (front.set! i v) (full.set! i v) := by
  unfold Prefix at *
  simp only [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,Array.size_setIfInBounds,List.take_set,h]

variable (r : Request) (inside : r.stop≤r.size)

theorem sent_ :
    prepareCall (sent r) [2,9,8] [window] =
      .ok (some ((r.overwrite inside).args none,[(1,parent r)])) := by
  have desc : readByteView (sent r) ([2,9,8]:List Nat)[window.position]! = .ok (parent r) := rfl
  have start : readArg (sent r) window.start = .ok r.first := rfl
  have count : readArg (sent r) window.count = .ok r.width.toUInt64 := rfl
  have n : r.width.toUInt64.toNat=r.width := UInt64.toNat_ofNat_of_lt' r.sized
  have narrowed : (parent r).window r.first.toNat r.width window.stride = some (r.overwrite inside).dst := by
    have fit : ¬ r.first.toNat + r.width > (parent r).length := Nat.not_lt_of_ge inside
    rw [ByteView.window,if_neg fit]
    simp [parent,window,Request.offset,Request.overwrite,Request.start,Loan.view,Loan.window]
  simp only [prepareCall,prepareWindows,desc,start,count,n,narrowed,bind,Except.bind,pure,Except.pure]
  rfl

theorem received_ (pref : Prefix ((r.overwrite inside).args (width_ r)) full) :
    restoreArgs (moveArgs (sent r) [2,9,8]) [2,9,8] (restoreParents [(1,parent r)] full) = received r := by
  rw [Range.restore_moved]
  change restoreArgs (sent r) [2,9,8] (full.set! 1 (Bytes.view (parent r))) = _
  rw [(prefSet pref _ _).restore (by change 3≤3;decide)]
  rfl

theorem lending (h : Writes p q) :
    run p r.policy q r.mem (fuel+2) 9 (work r r.live) =
      run p r.policy q (Loan.issued r.mem r.old) fuel 11 (sent r) := by
  let s := work r r.live (width_ r)
  have n : runOp r.policy (work r r.live) r.mem (.len 7 2) = .ok ⟨true,s,r.mem⟩ := rfl
  have root : liveAt s 0 = .ok (.buffer r.cap r.live) := rfl
  have lend : runOp r.policy s r.mem (.lend 9 0 (.buffer (.scalar .octet)) .octet) = .ok ⟨true,sent r,Loan.issued r.mem r.old⟩ :=
    Loan.lend root
  rw [step (h.body.site 9) n,if_pos rfl,step (h.body.site 10) lend,if_pos rfl]

include inside in
theorem reclaimed (h : Writes p q) :
    Returns p r.policy 3 ⟨q,15,received r⟩ (Loan.issued r.mem r.written) true (r.args r.result) r.mem := by
  have loan : readByteView (received r) 9 = .ok (parent r) := rfl
  have root : liveAt (received r) 0 = .ok (.buffer r.cap r.live) := rfl
  have give : runOp r.policy (received r) (Loan.issued r.mem r.written) (.restore 0 9 (.buffer (.scalar .octet)) .octet true) =
      .ok ⟨true,returned r,r.mem⟩ := by
    have size : r.live.size = r.written.size := r.extent.trans (CopyBytes.write_size ..).symm
    rw [Loan.reclaim size r.closed loan root,(r.inPlace inside).2]
    rfl
  have close : runOp r.policy (returned r) r.mem (.endLoans [9]) =
      .ok ⟨true,work r r.result (width_ r) (width_ r),r.mem⟩ := rfl
  exact ⟨_,(step (h.body.site 15) give).trans ((step (h.body.site 14) close).trans (ret (h.body.site 12))),rfl⟩

theorem Writes.inPlace (h : Writes p q) (r : Request) (inside : r.stop≤r.size) :
    Returns p r.policy (22+8*r.spec.units) ⟨q,9,work r r.live⟩ r.mem r.spec.ok r.spec.out r.mem := by
  let t := r.overwrite inside
  have permit : r.ok := by
    apply decide_eq_true
    have lo : r.start≤r.stop := Nat.le_add_right ..
    exact ⟨Nat.le_trans lo inside,Nat.le_trans inside r.valid⟩
  have yes : t.ok := decide_eq_true (Nat.le_refl r.width)
  have copy : Returns p r.policy (16+8*r.width) (Machine.frame h.copy.proc (t.args none))
      (Loan.issued r.mem r.old) true (t.args (width_ r)) (Loan.issued r.mem r.written) := by
    have run_ := h.copy.cert.executes t
    simp only [Adapter.Call.runs,Transfer.Request.spec,yes,↓reduceIte] at run_
    rw [show t.copied t.n = Loan.issued r.mem r.written from (r.inPlace inside).1] at run_
    exact run_
  have site : q.code[11]?=some (.step (.call h.copy.name [] [2,9,8] [window]) 15 17) := h.body.site 11
  have result := invoke site (sent_ r inside) h.copy.found h.copy.ordinary copy
    (fun _ fields => received_ r inside fields) (reclaimed r inside h)
  simp only [Request.spec,Request.trim,Nat.not_lt_of_ge inside,permit,↓reduceIte,Nat.add_zero]
  exact (result.before (lending r h)).extend (by omega)
end Vive.Core.Reference.Library.ByteCopy.Write
