-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.ReferenceHistory

/-! A complete ascending exchange rotates the incoming value through the live interval.
    The recipe records the exact instructions and their Reference exit frame. -/

namespace Vive.Core.ExchangeRuns

private def Advance (cursor : Nat) (x y : Arg) : Prop :=
  (x = .reg cursor ∧ y = .lit 1) ∨ (x = .lit 1 ∧ y = .reg cursor)

/-- A single comparison, exchange and unit advance, with an optional jump
    back to the comparison. The limit survives both writes. -/
structure Loop (p : CheckedProc) (head : Nat) where
  store : Nat
  cursor : Nat
  item : Nat
  limit : Arg
  finish : Nat
  independent : [store,cursor,item].Nodup ∧ limit ≠ .reg store ∧ limit ≠ .reg cursor ∧ limit ≠ .reg item
  path : ∃ body advance back failure no x y,
    p.code[head]? = some (.step (.cmp .lt (.reg cursor) limit) body finish) ∧
    p.code[body]? = some (.step (.exchange store (.reg cursor) item) advance failure) ∧
    p.code[advance]? = some (.step (.bin .add cursor x y) back no) ∧
    Advance cursor x y ∧ (back = head ∨ p.code[back]? = some (.jump head))

private def target (p : CheckedProc) (pc : Nat) : {j // pc = j ∨ p.code[pc]? = some (.jump j)} :=
  match p.code[pc]? with
  | some (.jump dst) => ⟨dst,Or.inr rfl⟩
  | _ => ⟨pc,Or.inl rfl⟩

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  match test : p.code[head]? with
  | some (.step (.cmp .lt (.reg cursor) limit) body finish) =>
    match move : p.code[body]? with
    | some (.step (.exchange store (.reg pos) item) advance failure) =>
      match step : p.code[advance]? with
      | some (.step (.bin .add dst x y) back no) =>
        let dest := target p back
        if live : [store,cursor,item].Nodup ∧ limit ≠ .reg store ∧ limit ≠ .reg cursor ∧ limit ≠ .reg item then
          if h : cursor = pos ∧ cursor = dst ∧
              ((x = .reg cursor ∧ y = .lit 1) ∨ (x = .lit 1 ∧ y = .reg cursor)) ∧
              dest.val = head then
            return ⟨store,cursor,item,limit,finish,live,body,advance,back,failure,no,x,y,
              test,by simpa only [h.1] using move,by simpa only [h.2.1] using step,h.2.2.1,h.2.2.2 ▸ dest.property⟩
          else none
        else none
      | _ => none
    | _ => none
  | _ => none

open Reference

private def contents (capacity : Option Nat) (xs : List Value) : Value :=
  match capacity with
  | some n => .buffer n xs.toArray
  | none => .record xs

def frame (q : Loop p head) (s : Slots) (capacity : Option Nat) (xs : List Value)
    (item : Value) (pos : UInt64) : Slots :=
  ((s.set! q.store (some (contents capacity xs))).set! q.item (some item)).set! q.cursor (some (.word pos))

def Fits (q : Loop p head) (s : Slots) : Prop :=
  q.store < s.size ∧ q.item < s.size ∧ q.cursor < s.size

private theorem frame_reads (q : Loop p head) (ok : Fits q s) :
    let st := frame q s cap xs item pos
    readArg st (.reg q.cursor) = .ok pos ∧
    liveAt st q.store = .ok (contents cap xs) ∧
    liveAt st q.item = .ok item ∧ readArg st q.limit = readArg s q.limit := by
  obtain ⟨slots,hs,hi,hc⟩ := q.independent
  simp at slots
  cases bound : q.limit <;> simp [bound] at hs hi hc <;>
    simp [frame,readArg,liveAt,Array.set!_eq_setIfInBounds,Ne.symm,slots,
      ok.1,ok.2.1,ok.2.2,bind,Except.bind,pure,Except.pure,hs,hi,hc]

private theorem frame_update (q : Loop p head) :
    frame q (frame q s cap xs item pos) cap ys next dst = frame q s cap ys next dst := by
  simp only [frame,Array.set!_eq_setIfInBounds]
  apply Array.ext_getElem?
  intro i
  by_cases hs : q.store = i <;> by_cases hi : q.item = i <;> by_cases hc : q.cursor = i <;>
    simp [Array.getElem?_setIfInBounds,hs,hi,hc]

private theorem exchange_here (before after : List Value) (incoming tail : Value) (cap : Option Nat)
    (fit : before.length < 2^64)
    (root : liveAt s r = .ok (contents cap (before ++ tail :: after)))
    (read : readArg s i = .ok before.length.toUInt64) (held : liveAt s h = .ok incoming) :
    runOp policy s mem (.exchange r i h) = .ok ⟨true,
      (s.set! r (some (contents cap (before ++ incoming :: after)))).set! h tail, mem⟩ := by
  cases cap <;> simp [runOp,root,read,held,readBuffer,contents,IndexedBuffer.exchange,
    UInt64.toNat_ofNat_of_lt' fit,bind,Except.bind,pure,Except.pure]

private theorem follow (q : Loop p head) (mem : Memory)
    (start : History prog policy p initial head st)
    (hit : runOp policy st mem (.cmp .lt (.reg q.cursor) q.limit) = .ok ⟨true,st,mem⟩)
    (swap : runOp policy st mem (.exchange q.store (.reg q.cursor) q.item) = .ok ⟨true,mid,mem⟩)
    (inc : ∀ x y, Advance q.cursor x y → runOp policy mid mem (.bin .add q.cursor x y) = .ok ⟨true,next,mem⟩) :
    History prog policy p initial head next := by
  obtain ⟨body,advance,back,_,_,x,y,test,move,step,bump,edge⟩ := q.path
  have enter : History prog policy p initial body st := History.op start test hit
  have exchanged : History prog policy p initial advance mid := History.op enter move swap
  have path : History prog policy p initial back next := History.op exchanged step (inc x y bump)
  rcases edge with eq | jump
  · rwa [eq] at path
  · exact History.jump path jump

private theorem lap (q : Loop p head) (ok : Fits q s) (mem : Memory)
    (read : readArg s q.limit = .ok stop)
    (below : before.length < stop.toNat)
    (start : History prog policy p initial head
      (frame q s cap (before ++ old :: after) incoming before.length.toUInt64)) :
    History prog policy p initial head
      (frame q s cap (before ++ incoming :: after) old (before.length+1).toUInt64) := by
  let pos := before.length.toUInt64
  have fit : before.length < 2^64 := Nat.lt_trans below stop.toNat_lt
  let st := frame q s cap (before ++ old :: after) incoming pos
  let seq := contents cap (before ++ incoming :: after)
  let mid := (st.set! q.store (some seq)).set! q.item (some old)
  have ins := frame_reads (xs := before ++ old :: after) (item := incoming) (pos := pos) (cap := cap) q ok
  have hit : runOp policy st mem (.cmp .lt (.reg q.cursor) q.limit) = .ok ⟨true,st,mem⟩ := by
    rw [runOp,ins.1,ins.2.2.2,read]
    simp [IR.Cmp.eval,pos,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit,below,bind,Except.bind,pure,Except.pure]
  have swap : runOp policy st mem (.exchange q.store (.reg q.cursor) q.item) = .ok ⟨true,mid,mem⟩ :=
    exchange_here before after incoming old cap fit ins.2.1 ins.1 ins.2.2.1
  have holds : readArg mid (.reg q.cursor) = .ok pos := by
    have hs := q.independent.1
    simp at hs
    rw [←ins.1]
    simp [mid,st,readArg,liveAt,Array.set!_eq_setIfInBounds,Ne.symm,hs]
  have increment (x y) (bump : Advance q.cursor x y) : runOp policy mid mem (.bin .add q.cursor x y) =
      .ok ⟨true,frame q s cap (before ++ incoming :: after) old (before.length+1).toUInt64,mem⟩ := by
    have writes : mid.set! q.cursor (some (.word (pos+1))) =
        frame q s cap (before ++ incoming :: after) old (before.length+1).toUInt64 := by
      rw [show (before.length+1).toUInt64 = pos+1 by simp [pos,UInt64.ofNat_add]]
      exact frame_update q
    rcases bump with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [runOp,holds] <;> simp only [readArg,IR.Bin.eval,UInt64.add_comm 1 pos,writes,bind,Except.bind,pure,Except.pure]
  exact follow q mem start hit swap increment

/-- The checked loop reaches the limiting cursor with its final resident
    in the carrier. The new interval consists of the incoming value followed
    by the original middle, in order. Both exterior slices and the other
    frame slots keep their values. -/
theorem history (q : Loop p head) (ok : Fits q s) (mem : Memory) (read : readArg s q.limit = .ok stop)
    (before middle after : List Value) (incoming tail : Value)
    (bound : before.length+middle.length+1 = stop.toNat)
    (start : History prog policy p initial head
      (frame q s cap (before ++ (middle ++ tail :: after)) incoming before.length.toUInt64)) :
    History prog policy p initial q.finish
      (frame q s cap (before ++ incoming :: (middle ++ after)) tail stop) := by
  induction middle generalizing before incoming with
  | nil =>
    have done := lap q ok mem read (by omega) start
    have next : (before.length+1).toUInt64 = stop := by rw [show before.length+1 = stop.toNat by simpa using bound];simp
    rw [next] at done
    let st := frame q s cap (before ++ incoming :: after) tail stop
    have reads := frame_reads (xs := before ++ incoming :: after) (item := tail) (pos := stop) (cap := cap) q ok
    obtain ⟨body,_,_,_,_,_,_,test,_⟩ := q.path
    apply History.op done test (m := mem) (out := ⟨false,st,mem⟩)
    rw [runOp,reads.1,reads.2.2.2,read]
    simp [st,IR.Cmp.eval,bind,Except.bind,pure,Except.pure]
  | cons nexts rest ih =>
    have one := lap q ok mem read (by omega) start
    simpa using ih (before ++ [incoming]) nexts (by simp at *; omega) (by simpa using one)

end Vive.Core.ExchangeRuns
