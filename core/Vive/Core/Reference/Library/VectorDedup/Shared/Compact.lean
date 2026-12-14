-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Shared.Model

/-! Both compact branches restore their loans before handling a predicate refusal. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine
open Adjacent (edge routed resumeEdge)

open VectorInto (Cursor)
namespace Compact

structure Layout where
  cap : Nat
  cut : UInt64
  size : UInt64

def Layout.frame (l : Layout) (a : State) (c : Cursor) (x y : Option Value := none)
    (same : Option UInt64 := none) : Slots :=
  #[none,some a.policy,same.map Value.word,some (.compact l.cap c),x,y,none,word l.cut,word l.size,
    none,none,none,none]

def Layout.live (l : Layout) (a : State) (w : Window) := l.frame a (w.cursor 1) (some w.earlier)
def Layout.pair (l : Layout) (a : State) (w : Window) (y : Value) (flag : Option UInt64 := none) :=
  l.frame a (w.cursor 2) (some w.earlier) (some y) flag

def pc (side : Bool) := if side then 26 else 11
def loan (side : Bool) := if side then 11 else 9
def end_ (side : Bool) := if side then 53 else 51

variable (g : Certificate p q) (l : Layout)
include g

theorem close (c : Cursor) (a : State) (ok : Bool) :
    Returns p pol (2*c.unread.length+6) ⟨q,if ok then 47 else 7,l.frame a c⟩
      a.memory ok (slots l.cap c.contents a) a.memory := by
  let t : Slots := #[some (.buffer l.cap c.finish),some a.policy,none,none,none,none,none,
    word l.cut,word l.size,none,none,none,none]
  have done_ : Returns p pol 1 ⟨q,if ok then 48 else 8,t⟩ a.memory ok (slots l.cap c.contents a) a.memory := by
    cases ok <;> exact ⟨t,ret (g.body.site _),rfl⟩
  have ran := g.finish_.recovers (policy:=pol) (m:=a.memory) l.cap c
  apply Returns.extend (n:=Core.Compaction.Finish.cost c+1+1)
  · cases ok
    · exact g.finish_.call (g.body.site 7) rfl ran (by change 2 ≤ 3;decide) rfl done_
    · exact g.finish_.call (g.body.site 47) rfl ran (by change 2 ≤ 3;decide) rfl done_
  · simp only [Core.Compaction.Finish.cost,Core.Compaction.pending_size];split <;> omega

theorem last (a : State) (kept : Array Value) (gaps : Nat) (x : Value) (side : Bool) :
    Returns p pol 8 ⟨q,pc side,l.live a ⟨kept,gaps,x,[]⟩⟩
      a.memory true (slots l.cap (kept.toList ++ [x]) a) a.memory := by
  let s := l.live a ⟨kept,gaps,x,[]⟩
  let c : Cursor := ⟨kept.push x,gaps,([] : List Value)⟩
  have take : runOp pol s a.memory (.compactNext 3 5) = .ok ⟨false,s,a.memory⟩ := rfl
  have keep : runOp pol s a.memory (.compactKeep 3 4) = .ok ⟨true,l.frame a c,a.memory⟩ := rfl
  have site : q.code[pc side]? = some (.step (.compactNext 3 5) (pc side+1) 46) := by
    cases side <;> exact g.body.site _
  have done_ := ((close (pol:=pol) g l c a true).before (step (no:=46) (g.body.site 46) keep)).before (step site take)
  simpa [c,Core.Compaction.contents] using done_

theorem reject (a : State) (kept : Array Value) (gaps : Nat) (x y : Value) (xs : List Value) (side : Bool) :
    Returns p pol (2*xs.length+9) ⟨q,pc side+2,l.pair a ⟨kept,gaps,x,xs⟩ y⟩ a.memory false
      (slots l.cap (kept.toList ++ x::y::xs) a) a.memory := by
  let s := l.pair a ⟨kept,gaps,x,xs⟩ y
  let t := l.frame a ⟨kept.push x,gaps+1,xs⟩ none (some y)
  let c : Cursor := ⟨(kept.push x).push y,gaps,xs⟩
  have earlier : runOp pol s a.memory (.compactKeep 3 4) = .ok ⟨true,t,a.memory⟩ := rfl
  have later : runOp pol t a.memory (.compactKeep 3 5) = .ok ⟨true,l.frame a c,a.memory⟩ := rfl
  have finish_ := close (pol:=pol) g l c a false
  have one : q.code[pc side+2]? = some (.step (.compactKeep 3 4) (pc side+3) (pc side+2)) := by
    cases side <;> exact g.body.site _
  have two : q.code[pc side+3]? = some (.step (.compactKeep 3 5) (pc side+4) (pc side+3)) := by
    cases side <;> exact g.body.site _
  have endSite : q.code[pc side+4]? = some (.jump 7) := by cases side <;> exact g.body.site _
  have back := ((finish_.before (jump endSite)).before (step two later)).before (step one earlier)
  simpa [c,Core.Compaction.contents,List.append_assoc] using back

def Layout.borrowed (l : Layout) (a : State) (w : Window) (y : Value) (side : Bool) (flag : Option UInt64 := none) : Slots :=
  let later := some (Value.reference y)
  let earlier := some (Value.reference w.earlier)
  #[none,some a.policy,flag.map Value.word,some (.compact l.cap (w.cursor 2)),some w.earlier,some y,
    none,word l.cut,word l.size,if side then none else later,if side then none else earlier,
    if side then later else none,if side then earlier else none]

omit g in
private theorem restored (w : Window) (a b : State) (side : Bool) (y : Value) (flag : Option UInt64) :
    restoreArgs (l.borrowed a w y side) [1,loan side,loan side+1,2] (loans b y w.earlier flag) =
      l.borrowed b w y side flag := by cases side <;> rfl

theorem compare (side : Bool) (r : g.h.compared pol a y x b flag n)
    (rest : Returns p pol fuel ⟨q,if flag.isSome then pc side+8 else pc side+2,
      l.pair b ⟨kept,gaps,x,xs⟩ y flag⟩ b.memory ok out m) :
    Returns p pol (n+fuel+6) ⟨q,pc side,l.live a ⟨kept,gaps,x,y::xs⟩⟩ a.memory ok out m := by
  let w := Window.mk kept gaps x xs
  let live := l.live a ⟨kept,gaps,x,y::xs⟩
  let s := l.pair a w y
  let t := s.set! (loan side) (some (.reference y))
  let args := l.borrowed a w y side
  let back := l.borrowed b w y side flag
  have take : runOp pol live a.memory (.compactNext 3 5) = .ok ⟨true,s,a.memory⟩ := rfl
  have first : runOp pol s a.memory (.borrow (loan side) 5 {}) = .ok ⟨true,t,a.memory⟩ := rfl
  have second : runOp pol t a.memory (.borrow (loan side+1) 4 {}) = .ok ⟨true,args,a.memory⟩ := by
    cases side <;> rfl
  have clear : runOp pol back b.memory (.endLoans [loan side,loan side+1]) =
      .ok ⟨true,l.pair b w y flag,b.memory⟩ := by cases side <;> rfl
  have resume_ : Returns p pol (fuel+1) ⟨q,if flag.isSome then end_ side else end_ side+1,back⟩
      b.memory ok out m := by
    let j := if flag.isSome then pc side+8 else pc side+2
    have done_ : q.code[if flag.isSome then end_ side else end_ side+1]? =
        some (.step (.endLoans [loan side,loan side+1]) j j) := by
      cases flag <;> cases side <;> exact g.body.site _
    exact rest.before (step (yes:=j) (no:=j) done_ clear)
  have site : q.code[pc side+7]? = some (.step (.call g.h.compare.name [] [1,loan side,loan side+1,2] [])
      (end_ side) (edge g.h.mayReject (end_ side) (end_ side+1))) := by cases side <;> exact g.body.site _
  have passed : ([1,loan side,loan side+1,2].map fun i => args[i]!).toArray = loans a y x := by
    cases side <;> rfl
  have called := g.h.compare.call site passed r.2 (Nat.le_refl 4) (restored l w a b side y flag)
    (resumeEdge r.1 resume_)
  have lend₁ : q.code[pc side+5]? = some (.step (.borrow (loan side) 5 {}) (pc side+6) (pc side+6)) := by
    cases side <;> exact g.body.site _
  have lend₂ : q.code[pc side+6]? = some (.step (.borrow (loan side+1) 4 {}) (pc side+7) (pc side+7)) := by
    cases side <;> exact g.body.site _
  have skip : q.code[pc side+1]? = some (.jump (pc side+5)) := by cases side <;> exact g.body.site _
  have next : q.code[pc side]? = some (.step (.compactNext 3 5) (pc side+1) 46) := by cases side <;> exact g.body.site _
  have ran := (called.before (step lend₂ second)).before (step lend₁ first)
  exact ((ran.before (jump skip)).before (step next take)).extend (by omega)

end Compact

end Vive.Core.Reference.Library.VectorDedup.Shared
