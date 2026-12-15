-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Observe
import Vive.Core.Reference.Library.VectorSplice.Finish
import Vive.Core.Reference.Library.VectorDrain.Close

namespace Vive.Core.Reference.Library.VectorSplice.Close
open Machine

structure Certificate (p : Checked) (q : CheckedProc) where
  next : Worker p (Observe.Certificate (.pop false) p)
  finish : Worker p (Finish.Certificate p)
  body : Body q (VectorDrain.closeCode next.target finish.target) 1

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let next ← Worker.find? p q 0 (Observe.certify? (.pop false) p)
  let finish ← Worker.find? p q 3 (Finish.certify? p)
  let body ← body? q (VectorDrain.closeCode next.target finish.target) 1
  return ⟨next,finish,body.down⟩

def Certificate.cost (h : Certificate p q) : Adapter.Cost := ⟨h.finish.cert.cost.fixed+11,max 11 h.finish.cert.cost.rate⟩

private def slots (cap : Nat) (w : Window) (item : Option Value := none) : Slots :=
  #[some (w.wrap cap),none,item]

private theorem next (h : Certificate p q) (w : Window) (c : VectorInto.Cursor)
    (reply : VectorInto.visit false w.removed = (c,item))
    (tail : Returns p policy n ⟨q,if item.isSome then 1 else 3,slots cap {w with removed:=c} item⟩
      m true out final) :
    Returns p policy (8+1+n) ⟨q,0,slots cap w⟩ m true out final := by
  have worker := h.next.cert.executes ⟨cap,w,m,policy⟩
  simp only [observe,Adapter.Call.runs,reply] at worker
  exact h.next.call (s:=slots cap w) (h.body.site 0) rfl worker (Nat.le_refl 2) rfl tail

private theorem empty (h : Certificate p q) (w : Window) (ready : Ready cap w)
    (stop : w.removed.pending.size=0) :
    Returns p policy (h.finish.cert.cost.bound w.size+2) ⟨q,3,slots cap w⟩
      m true (output cap w) (w.free cap m) := by
  let x : Finishing := ⟨⟨cap,w,m,policy⟩,ready,by rw [stop];decide⟩
  have worker := h.finish.cert.executes x
  simp only [Adapter.Call.runs,finish,x,stop,beq_self_eq_true,↓reduceIte] at worker
  let t := #[none,Collection.Dense.owned (w.result cap),none]
  have out : Returns p policy 1 ⟨q,4,t⟩ (w.free cap m) true (output cap w) (w.free cap m) :=
    ⟨t,ret (h.body.site 4),rfl⟩
  exact h.finish.call (s:=slots cap w) (h.body.site 3) rfl worker (Nat.le_refl 2) rfl out

private theorem retire (h : Certificate p q) (w : Window) (v : Value) :
    run p policy q m (n+2) 1 (slots cap w (some v)) =
      run p policy q (Reference.release v m) n 0 (slots cap w) := by
  have drop_ : runOp policy (slots cap w (some v)) m (.drop 2) =
      .ok ⟨true,slots cap w,Reference.release v m⟩ := rfl
  rw [step (h.body.site 1) drop_,if_pos rfl,jump (h.body.site 2)]

private def remaining (w : Window) (holes : Nat) (xs : List Value) : Window :=
  {w with removed:=⟨w.removed.kept,holes,xs⟩}

private theorem walk (h : Certificate p q) (w : Window) (ready : Ready cap w)
    (holes : Nat) (xs : List Value) :
    Returns p policy (h.cost.bound (w.size+xs.length)) ⟨q,0,slots cap (remaining w holes xs)⟩
      m true (output cap w) (w.free cap (VectorDrain.discard m xs)) := by
  induction xs generalizing holes m with
  | nil =>
    let a := remaining w holes []
    have r : Ready cap a := ⟨ready.other,ready.installed,ready.pending⟩
    have done := empty (m:=m) (policy:=policy) h a r rfl
    have final := next (item:=none) h a a.removed rfl done
    exact final.extend (by
      have room := Nat.mul_le_mul_right w.size (Nat.le_max_right 11 h.finish.cert.cost.rate)
      simp only [Adapter.Cost.bound,Certificate.cost,List.length_nil,Nat.add_zero]
      change 8+1+(h.finish.cert.cost.fixed+h.finish.cert.cost.rate*w.size+2) ≤
        h.finish.cert.cost.fixed+11+max 11 h.finish.cert.cost.rate*w.size
      omega)
  | cons v vs ih =>
    let a := remaining w holes (v::vs)
    let b := remaining w (holes+1) vs
    have go := (ih (m:=Reference.release v m) (holes+1)).before (retire h b v)
    have cont := next (item:=some v) h a b.removed rfl go
    exact cont.extend (by
      have enough := Nat.le_max_left 11 h.finish.cert.cost.rate
      simp only [Certificate.cost,Adapter.Cost.bound,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega)

/-- The removed residents still pending are dropped from the front in order.
    The checked finish then returns the same installed vector. -/
theorem Certificate.executes (h : Certificate p q) (x : Closing) :
    (close x).runs p q (h.cost.bound (x.val.value.size+x.val.value.removed.unread.length)) := by
  dsimp only [close,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.body.vacant]
  obtain ⟨⟨cap,⟨c,other,cut,mode⟩,m,pol⟩,ready⟩ := x
  obtain ⟨kept,holes,xs,shape⟩ := c.as_mk
  subst c
  dsimp only
  rw [Core.Compaction.unread_mk]
  exact walk h _ ready holes xs

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation close p q) := do
  let proof ← certify? p q
  return ⟨proof.cost,proof.executes⟩

end Vive.Core.Reference.Library.VectorSplice.Close
