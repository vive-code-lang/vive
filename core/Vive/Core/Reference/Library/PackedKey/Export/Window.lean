-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Cursor

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter
abbrev Slot := Symbol F Part
def num (w : F) : Slot := .word w.asNumber
def span (s : Store) : Slot := .object (.atom s)
def key : Slot := .object (.ref (.tuple [.atom .owner,.word (.ref size)]))
def row : Template F Part := #[key,span .dst,num offset,num n]

private theorem opened (r : Given (.enter sz room)) {f : Template F Part}
    (src : f.object? v=some (.atom .dst)) (at_ : f.number? pos=some (.ref offset))
    (len : f.number? size_=some (.ref n)) :
    runOp policy ((values r.val).slots f) m (.openWindow ⟨j,v,pos,size_,none⟩)=
      .ok ⟨room,(values r.val).slots (if room then f.set! j (span .target) else f),m⟩ := by
  let e := values r.val
  let x := r.val.x
  have view : readByteView (e.slots f) v=.ok x.dst := by unfold readByteView;rw [e.held src];rfl
  have at_ : readArg (e.slots f) pos=.ok x.offset := e.arg at_
  have len : readArg (e.slots f) size_=.ok x.count := e.arg len
  have get : readWindowStart (e.slots f) pos x.dst.length.toUInt64 x.count none=.ok (some x.offset) := by
    simp only [readWindowStart,at_,bind,Except.bind,pure,Except.pure]
  have eq := x.opened
  change x.dst.window x.offset.toNat x.count.toNat=_ at eq
  change runOp policy (e.slots f) _ _=_
  simp only [runOp,view,len,get,bind,Except.bind,pure,Except.pure,Option.bind,eq]
  have flag : decide x.room=room := (entry r).2.2
  cases room
  · rw [if_neg (of_decide_eq_false flag)];rfl
  · rw [if_pos (of_decide_eq_true flag)];simp only [↓reduceIte,Env.put];rfl

def window (s : Phase) (f : Template F Part) (m j v : Nat) pos qty :
    Option (Adapter.Effect (world s) (.openWindow ⟨j,v,pos,qty,none⟩) f m) :=
  match s with
  | .enter _ room =>
    if h : f.object? v=some (.atom .dst) ∧ f.number? pos=some (.ref offset) ∧ f.number? qty=some (.ref n) then
      some ⟨room,if room then f.set! j (span .target) else f,m,fun r=>opened r h.1 h.2.1 h.2.2⟩
    else none
  | _=>none
end Vive.Core.Reference.Library.PackedKey.Export
