-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Natural.Model

/-! Commit the pending survivor while tracking gaps left by discarded residents. -/
namespace Vive.Core.Reference.Library.VectorDedup.Natural
open Machine

open VectorInto (Cursor)
namespace Compact

structure Layout where
  cap : Nat
  cut : UInt64

def Layout.frame (l : Layout) (c : Cursor) (x y : Option Value := none)
    (flag : Option Value := none) : Slots :=
  #[none,some (.compact l.cap c),x,y,word l.cut,flag,none,none,none,none,none]

def Layout.live (l : Layout) (w : Window) (flag : Option Value := none) :=
  l.frame (w.cursor 1) (some w.earlier) none flag
def Layout.pair (l : Layout) (w : Window) (y : Value) (flag : Option Value := none) :=
  l.frame (w.cursor 2) (some w.earlier) (some y) flag

def pc (second : Bool) := if second then 16 else 6
def loan (second : Bool) := if second then 9 else 7

variable (g : Certificate p q) (l : Layout)
include g

theorem readSite (side : Bool) : q.code[pc side]? = some (.step (.compactNext 1 3) (pc side+1) 30) := by
  cases side <;> exact g.body.site _

theorem last (flag : Option Value) (kept : Array Value) (gaps : Nat) (x : Value) (side : Bool) :
    Returns p pol 8 ⟨q,pc side,l.live ⟨kept,gaps,x,[]⟩ flag⟩ m true (slots l.cap (kept.toList ++ [x])) m := by
  let s := l.live ⟨kept,gaps,x,[]⟩ flag
  let c : Cursor := ⟨kept.push x,gaps,([] : List Value)⟩
  let out : Slots := #[some (.buffer l.cap c.finish),none,none,none,word l.cut,flag,none,none,none,none,none]
  have take : runOp pol s m (.compactNext 1 3) = .ok ⟨false,s,m⟩ := rfl
  have keep : runOp pol s m (.compactKeep 1 2) = .ok ⟨true,l.frame c none none flag,m⟩ := rfl
  have done_ : Returns p pol 1 ⟨q,32,out⟩ m true (slots l.cap c.contents) m :=
    ⟨out,ret (g.body.site 32),rfl⟩
  have closed := g.finish_.recovers (policy:=pol) (m:=m) l.cap c
  have small : Core.Compaction.Finish.cost c ≤ 4 := by
    simp only [Core.Compaction.Finish.cost,Core.Compaction.pending_size,show c.unread = [] from rfl]
    split <;> decide
  have finish_ := g.finish_.call (s:=l.frame c none none flag) (g.body.site 31) rfl (closed.extend small)
    (by change 2 ≤ 3;decide) rfl done_
  have ran := (finish_.before (step (no:=30) (g.body.site 30) keep)).before (step (readSite g side) take)
  simpa [c,Core.Compaction.contents] using ran

theorem advance (side : Bool)
    (rest : Returns p pol n ⟨q,6,l.live ⟨kept.push x,gaps,y,xs⟩ (word 0)⟩ m true out e) :
    Returns p pol (n+4) ⟨q,pc side+8,l.pair ⟨kept,gaps,x,xs⟩ y (word 0)⟩ m true out e := by
  let w := Window.mk kept gaps x xs
  let next := Window.mk (kept.push x) gaps y xs
  let t := l.frame (next.cursor 1) none (some y) (word 0)
  have keep : runOp pol (l.pair w y (word 0)) m (.compactKeep 1 2) = .ok ⟨true,t,m⟩ := rfl
  have move : runOp pol t m (.move 3 2) = .ok ⟨true,l.live next (word 0),m⟩ := rfl
  have skip : q.code[pc side+8]? = some (.jump 27) := by cases side <;> exact g.body.site _
  have moved := (rest.before (jump (g.body.site 29))).before (step (g.body.site 28) move)
  exact (moved.before (step (g.body.site 27) keep)).before (jump skip)

theorem duplicate (side : Bool)
    (rest : Returns p pol n ⟨q,pc (!side),l.live ⟨kept,gaps+1,x,xs⟩ (word 1)⟩ (release y m) true out e) :
    Returns p pol (n+2) ⟨q,pc side+9,l.pair ⟨kept,gaps,x,xs⟩ y (word 1)⟩ m true out e := by
  let s := l.pair ⟨kept,gaps,x,xs⟩ y (word 1)
  let t := l.live ⟨kept,gaps+1,x,xs⟩ (word 1)
  have clean : runOp pol s m (.drop 3) = .ok ⟨true,t,release y m⟩ := rfl
  have next : Returns p pol (n+1) ⟨q,pc side+10,t⟩ (release y m) true out e := by
    cases side
    · exact rest.extend (by omega)
    · exact rest.before (jump (g.body.site 26))
  have site : q.code[pc side+9]? = some (.step (.drop 3) (pc side+10) (pc side+10)) := by
    cases side <;> exact g.body.site _
  exact next.before (step site clean)

def Layout.borrowed (l : Layout) (w : Window) (y : Value) (second : Bool) (flag : Option Value)
    (later := true) : Slots :=
  let a := view w.earlier
  let b := if later then view y else none
  #[none,some (.compact l.cap (w.cursor 2)),some w.earlier,some y,word l.cut,flag,none,
    if second then none else a,if second then none else b,if second then a else none,if second then b else none]

omit g in
private theorem answered (w : Window) (y : Value) (side same : Bool) :
    restoreArgs (l.borrowed w y side (word 1)) [loan side,loan side+1,5] (args w.earlier y same) =
      l.borrowed w y side (word (bit same)) := by cases side <;> rfl

theorem compare (side : Bool) (flag : Option Value) {same : Bool} (r : Compares g.cmp pol m x y same n)
    (rest : Returns p pol k ⟨q,if same then pc side+9 else pc side+8,
        l.pair ⟨kept,gaps,x,xs⟩ y (word (bit same))⟩ m true out e) :
    Returns p pol (n+k+8) ⟨q,pc side,l.live ⟨kept,gaps,x,y::xs⟩ flag⟩ m true out e := by
  let w := Window.mk kept gaps x xs
  let a := l.pair w y flag
  let b := l.borrowed w y side flag false
  let c := l.borrowed w y side flag
  let s := l.borrowed w y side (word 1)
  let t := l.borrowed w y side (word (bit same))
  let u := l.borrowed w y side (word (bit same)) false
  let v := l.pair w y (word (bit same))
  have take : runOp pol (l.live ⟨kept,gaps,x,y::xs⟩ flag) m (.compactNext 1 3) = .ok ⟨true,a,m⟩ := rfl
  have left : runOp pol a m (.borrow (loan side) 2 {}) = .ok ⟨true,b,m⟩ := by cases side <;> rfl
  have right : runOp pol b m (.borrow (loan side+1) 3 {}) = .ok ⟨true,c,m⟩ := by cases side <;> rfl
  have seed : runOp pol c m (.set 5 (.lit 1)) = .ok ⟨true,s,m⟩ := rfl
  have freeR : runOp pol t m (.drop (loan side+1)) = .ok ⟨true,u,m⟩ := by
    rw [drop_ref (v:=y) (by cases side <;> rfl)];cases side <;> rfl
  have freeL : runOp pol u m (.drop (loan side)) = .ok ⟨true,v,m⟩ := by
    rw [drop_ref (v:=x) (by cases side <;> rfl)];cases side <;> rfl
  have test : runOp pol v m (.cmp .eq (.reg 5) (.lit 0)) = .ok ⟨!same,v,m⟩ := by cases same <;> rfl
  have ready : Returns p pol k ⟨q,if !same then pc side+8 else pc side+9,v⟩ m true out e := by
    cases same <;> exact rest
  let at_ := pc side
  let j := loan side
  have test_ : q.code[at_+7]? = some (.step (.cmp .eq (.reg 5) (.lit 0)) (at_+8) (at_+9)) := by
    cases side <;> exact g.body.site _
  have outL : q.code[at_+6]? = some (.step (.drop j) (at_+7) (at_+7)) := by cases side <;> exact g.body.site _
  have outR : q.code[at_+5]? = some (.step (.drop (j+1)) (at_+6) (at_+6)) := by cases side <;> exact g.body.site _
  have after_ := ((ready.before (step test_ test)).before (step outL freeL)).before (step outR freeR)
  have call_ : q.code[at_+4]? = some (.step (.call g.cmp.name [] [j,j+1,5] []) (at_+5) (at_+5)) := by
    cases side <;> exact g.body.site _
  have pass : ([j,j+1,5].map fun k => s[k]!).toArray = args x y := by cases side <;> rfl
  have called := g.cmp.call call_ pass r (Nat.le_refl 3) (answered l w y side same) after_
  have init : q.code[at_+3]? = some (.step (.set 5 (.lit 1)) (at_+4) (at_+4)) := by cases side <;> exact g.body.site _
  have inR : q.code[at_+2]? = some (.step (.borrow (j+1) 3 {}) (at_+3) (at_+3)) := by cases side <;> exact g.body.site _
  have inL : q.code[at_+1]? = some (.step (.borrow j 2 {}) (at_+2) (at_+2)) := by cases side <;> exact g.body.site _
  have ran := ((called.before (step init seed)).before (step inR right)).before (step inL left)
  exact (ran.before (step (readSite g side) take)).extend (by omega)

theorem walk (h : Walk g.cmp pol input m output e ticks) :
    ∀ (side : Bool) (flag : Option Value) (kept : Array Value) (gaps : Nat) (x : Value) (xs : List Value), input = x::xs →
      Returns p pol (ticks+12*xs.length+8) ⟨q,pc side,l.live ⟨kept,gaps,x,xs⟩ flag⟩ m true
        (slots l.cap (kept.toList ++ output)) e := by
  induction h with
  | empty => intro _ _ _ _ _ _ eq;cases eq
  | last =>
    intro side flag kept gaps _ _ eq;cases eq
    exact last g l flag kept gaps _ side
  | @distinct m x y n xs ys e k r rest ih =>
    intro side flag kept gaps _ _ eq;cases eq
    have moved := advance g l side (ih false (word 0) (kept.push x) gaps _ _ rfl)
    rw [show (kept.push x).toList ++ ys = kept.toList ++ x::ys by simp [List.append_assoc]] at moved
    exact (compare g l side flag r moved).extend (by simp only [List.length_cons];omega)
  | same r rest ih =>
    intro side flag kept gaps _ _ eq;cases eq
    have done_ := duplicate g l side (ih (!side) (word 1) kept (gaps+1) _ _ rfl)
    exact (compare g l side flag r done_).extend (by simp only [List.length_cons];omega)

end Compact

end Vive.Core.Reference.Library.VectorDedup.Natural
