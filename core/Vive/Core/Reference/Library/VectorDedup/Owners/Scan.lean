-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Owners.Model
import Vive.Core.Reference.Library.Call

namespace Vive.Core.Reference.Library.VectorDedup.Owners
open OwnerKey (Key)
open Machine

abbrev Equality (p : Checked) := Worker p (fun q => PLift (OwnerKey.Equal.Certificate q))

namespace Scan

def code (eq_ : String) : List Instr :=
  [.step (.borrowCell 2 0 (.lit 0)) 1 23, .step (.set 5 (.lit 1)) 2 2,
   .step (.borrowCell 3 0 (.reg 5)) 3 20, .step (.set 4 (.lit 1)) 4 4,
   .step (.call eq_ [] [2,3,4] []) 5 5, .step (.drop 2) 6 6,
   .step (.cmp .eq (.reg 4) (.lit 0)) 7 17, .step (.bin .add 5 (.reg 5) (.lit 1)) 8 8,
   .step (.borrowCell 2 0 (.reg 5)) 9 22, .step (.set 4 (.lit 1)) 10 10,
   .step (.call eq_ [] [3,2,4] []) 11 11, .step (.drop 3) 12 12,
   .step (.cmp .eq (.reg 4) (.lit 0)) 13 15, .step (.bin .add 5 (.reg 5) (.lit 1)) 14 14,
   .jump 2, .step (.drop 2) 16 16, .jump 18, .step (.drop 3) 18 18,
   .step (.bin .sub 1 (.reg 5) (.lit 1)) 19 19, .ret true,
   .step (.drop 2) 21 21, .ret false, .step (.drop 3) 23 23, .ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  cmp : Equality p
  body : Body q (code cmp.name) 4

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let cmp ← Worker.find? p q 4 OwnerKey.Equal.certify?
  let body ← body? q (code cmp.name) 4
  return ⟨cmp,body.down⟩

def view (r : Input) := Value.reference (.buffer r.cap (residents r.keys))
def reply (r : Input) (pos : Option Nat) := #[some (view r),pos.map (fun n => Value.word n.toUInt64)]
private def start (side : Bool) := if side then 8 else 2
private def last (side : Bool) := if side then 22 else 20
private def found (side : Bool) := if side then 15 else 17
private def at_ (side : Bool) := if side then 3 else 2

private def slots (r : Input) (pos : Nat) (side : Bool) (a b flag : Option Value) : Slots :=
  #[some (view r),none,if side then b else a,if side then a else b,flag,word pos.toUInt64]

private theorem borrow {r : Input} (data : liveAt f 0 = .ok (view r))
    (idx : readArg f arg = .ok i.toUInt64) (fit : i<UInt64.size) :
    runOp r.policy f r.mem (.borrowCell dst 0 arg) =
    .ok (match r.keys[i]? with
      | none => ⟨false,f,r.mem⟩
      | some x => ⟨true,f.set! dst (some x.view),r.mem⟩) := by
  have cell : (residents r.keys)[i]? = (r.keys[i]?).map Key.owner := by simp [residents]
  simp only [runOp,idx,data,view,UInt64.toNat_ofNat_of_lt' fit,cell,bind,Except.bind,pure,Except.pure]
  cases r.keys[i]? <;> rfl

private theorem lend (r : Input) (side : Bool) (i : Nat) (x : Key) (tail_ : List Key)
    (fits : i<UInt64.size) (cell : r.keys[i]? = tail_.head?) :
    let f := slots r i side (some x.view) none flag
    runOp r.policy f r.mem (.borrowCell (at_ (!side)) 0 (.reg 5)) =
      .ok ⟨!tail_.isEmpty,slots r i side (some x.view) (tail_.head?.map Key.view) flag,r.mem⟩ := by
  intro f
  rw [borrow (r:=r) (i:=i) rfl rfl fits,cell]
  cases side <;> cases tail_ <;> rfl

theorem drop_view (held : liveAt f j = .ok (.reference v)) :
    runOp policy f m (.drop j) = .ok ⟨true,f.set! j none,m⟩ := by
  simp only [runOp,held,Reference.release,bind,Except.bind,pure,Except.pure]

private theorem over (h : Certificate p q) (r : Input) (i : Nat) (side : Bool) (x : Key) :
    Returns p r.policy 2 ⟨q,last side,slots r i side (some x.view) none flag⟩
      r.mem false (reply r none) r.mem := by
  let f := slots r i side (some x.view) none flag
  let t := slots r i side none none flag
  have release_ : runOp r.policy f r.mem (.drop (at_ side)) = .ok ⟨true,t,r.mem⟩ := by
    rw [drop_view (v:=x.owner) (by cases side <;> rfl)]
    cases side <;> rfl
  have drop_ : q.code[last side]? = some (.step (.drop (at_ side)) (last side+1) (last side+1)) := by
    cases side <;> exact h.body.site _
  have ret_ : q.code[last side+1]? = some (.ret false) := by cases side <;> exact h.body.site _
  exact ⟨t,(step drop_ release_).trans (ret ret_),rfl⟩

private theorem accept (h : Certificate p q) (r : Input) (i : Nat) (side : Bool) (y : Key) :
    Returns p r.policy 4 ⟨q,found side,slots r (i+1) side none (some y.view) (word 1)⟩
      r.mem true (reply r (some i)) r.mem := by
  let f := slots r (i+1) side none (some y.view) (word 1)
  let t := slots r (i+1) side none none (word 1)
  let out := t.set! 1 (word i.toUInt64)
  have release_ : runOp r.policy f r.mem (.drop (at_ (!side))) = .ok ⟨true,t,r.mem⟩ := by
    rw [drop_view (v:=y.owner) (by cases side <;> rfl)]
    cases side <;> rfl
  have sub : runOp r.policy t r.mem (.bin .sub 1 (.reg 5) (.lit 1)) = .ok ⟨true,out,r.mem⟩ := by
    have e : (i+1).toUInt64-1=i.toUInt64 := by
      rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add i 1,UInt64.add_sub_cancel]
    unfold out;rw [←e];rfl
  have emit : Returns p r.policy 2 ⟨q,18,t⟩ r.mem true (reply r (some i)) r.mem :=
    ⟨out,(step (h.body.site 18) sub).trans (ret (h.body.site 19)),rfl⟩
  cases side with
  | false => exact (emit.before (step (h.body.site 17) release_)).extend (by omega)
  | true => exact (emit.before (jump (h.body.site 16))).before (step (h.body.site 15) release_)

private theorem again (h : Certificate p q) (r : Input) (i : Nat) (side : Bool) (y : Key)
    (next : Returns p r.policy n ⟨q,start (!side),slots r (i+1) (!side) (some y.view) none (word 0)⟩
      r.mem tag result r.mem) :
    Returns p r.policy (n+2) ⟨q,start side+5,slots r i side none (some y.view) (word 0)⟩
      r.mem tag result r.mem := by
  have inc : runOp r.policy (slots r i side none (some y.view) (word 0)) r.mem
      (.bin .add 5 (.reg 5) (.lit 1)) =
      .ok ⟨true,slots r (i+1) (!side) (some y.view) none (word 0),r.mem⟩ := by
    unfold slots;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add i 1]
    cases side <;> rfl
  cases side with
  | false => exact (next.before (step (no:=8) (h.body.site 7) inc)).extend (by omega)
  | true => exact (next.before (jump (h.body.site 14))).before (step (h.body.site 13) inc)

private theorem test (h : Certificate p q) (r : Input) (i : Nat) (side : Bool) (x y : Key)
    (rest : Returns p r.policy n
      ⟨q,if x.same y then found side else start side+5,
        slots r i side none (some y.view) (word (if x.same y then 1 else 0))⟩
      r.mem tag result r.mem) :
    Returns p r.policy (6*y.cells.size+11+n)
      ⟨q,start side+1,slots r i side (some x.view) (some y.view) flag⟩ r.mem tag result r.mem := by
  let pc := start side
  let w := if x.same y then (1:UInt64) else 0
  let before := slots r i side (some x.view) (some y.view) flag
  let args := slots r i side (some x.view) (some y.view) (word 1)
  let both := slots r i side (some x.view) (some y.view) (word w)
  let tail_ := slots r i side none (some y.view) (word w)
  have set_ : q.code[pc+1]? = some (.step (.set 4 (.lit 1)) (pc+2) (pc+2)) := by
    cases side <;> exact h.body.site _
  have call_ : q.code[pc+2]? = some (.step (.call h.cmp.name [] [at_ side,at_ (!side),4] [])
      (pc+3) (pc+3)) := by cases side <;> exact h.body.site _
  have drop_ : q.code[pc+3]? = some (.step (.drop (at_ side)) (pc+4) (pc+4)) := by
    cases side <;> exact h.body.site _
  have branch : q.code[pc+4]? = some (.step (.cmp .eq (.reg 4) (.lit 0)) (pc+5) (found side)) := by
    cases side <;> exact h.body.site _
  have put : runOp r.policy before r.mem (.set 4 (.lit 1)) = .ok ⟨true,args,r.mem⟩ := rfl
  have dropX : runOp r.policy both r.mem (.drop (at_ side)) = .ok ⟨true,tail_,r.mem⟩ := by
    rw [drop_view (v:=x.owner) (by cases side <;> rfl)]
    cases side <;> rfl
  have compare_ : runOp r.policy tail_ r.mem (.cmp .eq (.reg 4) (.lit 0)) =
      .ok ⟨!(x.same y),tail_,r.mem⟩ := by
    unfold tail_ w;cases x.same y <;> rfl
  have resumed := step (p:=p) (n:=n) branch compare_
  have pc_ : (if !(x.same y) then pc+5 else found side) =
      if x.same y then found side else pc+5 := by cases x.same y <;> rfl
  rw [pc_] at resumed
  have tailRun := (rest.before resumed).before (step drop_ dropX)
  have worker := h.cmp.cert.down.compares (p:=p) (policy:=r.policy) (m:=r.mem) x y 1
  have ran := h.cmp.call (s:=args) call_ (by cases side <;> rfl)
    worker (by exact Nat.le_refl 3) (by cases side <;> rfl) tailRun
  exact (ran.before (step set_ put)).extend (by omega)

private theorem scan (h : Certificate p q) (r : Input) (before : List Key)
    (x : Key) (ys : List Key) (side : Bool) (flag : Option Value)
    (present : r.keys = before ++ x::ys) :
    let pos := seek before.length x ys
    Returns p r.policy (16*size ys+3)
      ⟨q,start side,slots r (before.length+1) side (some x.view) none flag⟩
      r.mem pos.isSome (reply r pos) r.mem := by
  have read (before : List Key) (x : Key) (ys : List Key) (side : Bool) (flag : Option Value)
      (present : r.keys = before ++ x::ys) (fuel : Nat) :
      Library.run p r.policy q r.mem (fuel+1) (start side)
          (slots r (before.length+1) side (some x.view) none flag) =
        Library.run p r.policy q r.mem fuel (if !ys.isEmpty then start side+1 else last side)
          (slots r (before.length+1) side (some x.view) (ys.head?.map Key.view) flag) := by
    have fits : before.length+1 < UInt64.size := by
      have e := r.fits
      simp only [present,List.length_append,List.length_cons] at e;omega
    have cell : r.keys[before.length+1]? = ys.head? := by
      rw [present,List.getElem?_append,if_neg (by omega),show before.length+1-before.length=1 by omega]
      cases ys <;> rfl
    have site : q.code[start side]? =
        some (.step (.borrowCell (at_ (!side)) 0 (.reg 5)) (start side+1) (last side)) := by
      cases side <;> exact h.body.site _
    exact step site (lend (flag:=flag) r side _ x ys fits cell)
  induction ys generalizing before side x flag with
  | nil =>
    exact (over (flag:=flag) h r (before.length+1) side x).before (read _ _ [] _ _ present 2)
  | cons y ys ih =>
    let pos := seek before.length x (y::ys)
    have reply_ : Returns p r.policy (16*size ys+5)
      ⟨q,if x.same y then found side else start side+5,
        slots r (before.length+1) side none (some y.view) (word (if x.same y then 1 else 0))⟩
      r.mem pos.isSome (reply r pos) r.mem := by
      by_cases e : x.same y
      · simp only [pos,seek,e,↓reduceIte,Option.isSome]
        exact (accept h r before.length side y).extend (by omega)
      · simp only [pos,seek,e,↓reduceIte]
        have next := ih (before++[x]) y (!side) (word 0) (by simp [present])
        simp only [List.length_append,List.length_singleton] at next
        exact again h r (before.length+1) side y next
    have ran := (test (flag:=flag) h r (before.length+1) side x y reply_).before (read _ _ (y::ys) _ _ present _)
    exact ran.extend (by simp only [size,List.map_cons,List.sum_cons];omega)

/-- The reference walk alternates two borrowed elements and returns the
    index of the earlier member of the first equal pair. -/
theorem Certificate.returns (h : Certificate p q) (r : Input) :
    Returns p r.policy (16*size r.keys+5) (frame q (reply r none))
      r.mem (first r.keys).isSome (reply r (first r.keys)) r.mem := by
  rw [frame,entry_vacant_locals h.body.vacant]
  let f : Slots := #[some (view r),none,none,none,none,none]
  have open_ := borrow (r:=r) (f:=f) (arg:=.lit 0) (dst:=2) (i:=0) rfl rfl (by decide)
  cases e : r.keys with
  | nil =>
    simp only [e,List.getElem?_nil] at open_
    have no : Returns p r.policy 1 ⟨q,23,f⟩ r.mem false (reply r none) r.mem :=
      ⟨f,ret (h.body.site 23),rfl⟩
    exact (no.before (step (h.body.site 0) open_)).extend (by omega)
  | cons x xs =>
    simp only [e,List.getElem?_cons_zero] at open_
    have rest := scan h r [] x xs false none e
    have put : runOp r.policy (f.set! 2 (some x.view)) r.mem (.set 5 (.lit 1)) =
        .ok ⟨true,slots r 1 false (some x.view) none none,r.mem⟩ := rfl
    have entered := (rest.before (step (ok:=true) (h.body.site 1) put)).before (step (h.body.site 0) open_)
    exact entered.extend (by simp only [size,List.map_cons,List.sum_cons];omega)

end Scan
end Vive.Core.Reference.Library.VectorDedup.Owners
