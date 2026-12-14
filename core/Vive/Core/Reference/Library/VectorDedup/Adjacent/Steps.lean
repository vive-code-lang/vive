-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Model

namespace Vive.Core.Reference.Library.VectorDedup.Adjacent
open Machine
open VectorInto (Cursor)

theorem Certificate.last (e : Certificate p q) (l : Layout) (s : Context) (kept : Array Value)
    (gaps : Nat) (x : Value) :
    Returns p policy 8 ⟨q,8,l.live s ⟨kept,gaps,x,[]⟩⟩ s.memory true
      (frameSlots l.cap (kept.toList ++ [x]) s) s.memory := by
  let a := l.live s ⟨kept,gaps,x,[]⟩
  let c : Cursor := ⟨kept.push x,gaps,([] : List Value)⟩
  have read : runOp policy a s.memory (.compactNext 3 4) = .ok ⟨false,a,s.memory⟩ := rfl
  have save : runOp policy a s.memory (.compactKeep 3 5) = .ok ⟨true,l.slots s c,s.memory⟩ := rfl
  have done_ := ((e.close (policy:=policy) l s c true).before (step (no:=25) (e.body.site 25) save)).before (step (e.body.site 8) read)
  simpa [c,Core.Compaction.contents] using done_

theorem Certificate.compare (e : Certificate p q) (l : Layout)
    {same : Option UInt64} (run_ : e.h.compared policy ⟨s,y,x⟩ b same n)
    (rest : Returns p policy fuel ⟨q,if same.isSome then 14 else 10,l.pair kept gaps xs b same⟩
      b.state.memory tag fields after) :
    Returns p policy (n+fuel+3) ⟨q,8,l.live s ⟨kept,gaps,x,y::xs⟩⟩ s.memory tag fields after := by
  let a := l.live s ⟨kept,gaps,x,y::xs⟩
  let t := l.pair kept gaps xs ⟨s,y,x⟩ none
  have take : runOp policy a s.memory (.compactNext 3 4) = .ok ⟨true,t,s.memory⟩ := rfl
  have called := e.h.compare.call (s:=t) (e.body.site 13) rfl run_ (Nat.le_refl 5) rfl rest
  exact ((called.before (jump (e.body.site 9))).before (step (e.body.site 8) take)).extend (by omega)

theorem Certificate.rejected (e : Certificate p q) (l : Layout) (b : Pair)
    (kept : Array Value) (gaps : Nat) (xs : List Value) :
    Returns p policy (2*xs.length+9) ⟨q,10,l.pair kept gaps xs b none⟩ b.state.memory false
      (frameSlots l.cap (kept.toList ++ b.earlier :: b.later :: xs) b.state) b.state.memory := by
  let c : Cursor := ⟨(kept.push b.earlier).push b.later,gaps,xs⟩
  let temp := l.slots b.state ⟨kept.push b.earlier,gaps+1,xs⟩ (some b.later)
  have first : runOp policy (l.pair kept gaps xs b none) b.state.memory (.compactKeep 3 5) =
      .ok ⟨true,temp,b.state.memory⟩ := rfl
  have second : runOp policy temp b.state.memory (.compactKeep 3 4) =
      .ok ⟨true,l.slots b.state c,b.state.memory⟩ := rfl
  have closed := (e.close (policy:=policy) l b.state c false).before (jump (e.body.site 12))
  have ready := (closed.before (step (e.body.site 11) second)).before (step (e.body.site 10) first)
  simpa [c,Core.Compaction.contents,List.append_assoc] using ready

def Layout.answer (l : Layout) (s : Context) (w : Window) (value : UInt64) :=
  l.slots s (w.cursor 1) none (some w.earlier) (some value)

private theorem clearWord (held : liveAt s 6 = .ok (.word v)) :
    runOp policy s m (.drop 6) = .ok ⟨true,s.set! 6 none,m⟩ := by
  simp only [runOp,held,Reference.release,bind,Except.bind,pure,Except.pure]

theorem Certificate.continue_ (e : Certificate p q) (l : Layout) (value : UInt64)
    (tail_ : Returns p policy fuel ⟨q,8,l.live a w⟩ a.memory tag fields after) :
    Returns p policy (fuel+2) ⟨q,23,l.answer a w value⟩ a.memory tag fields after := by
  have clear : runOp policy (l.answer a w value) a.memory (.drop 6) =
      .ok ⟨true,l.live a w,a.memory⟩ := clearWord (v:=value) rfl
  exact (tail_.before (jump (e.body.site 24))).before (step (e.body.site 23) clear)

theorem Certificate.advance (e : Certificate p q) (l : Layout) (b : Pair)
    (tail_ : Returns p policy fuel ⟨q,8,l.live b.state ⟨kept.push b.earlier,gaps,b.later,xs⟩⟩
      b.state.memory tag fields after) :
    Returns p policy (fuel+6) ⟨q,14,l.pair kept gaps xs b (some 0)⟩
      b.state.memory tag fields after := by
  let w := Window.mk (kept.push b.earlier) gaps b.later xs
  let a := l.pair kept gaps xs b (some 0)
  let t := l.slots b.state (w.cursor 1) (some b.later) none (some 0)
  have zero : runOp policy a b.state.memory (.cmp .eq (.reg 6) (.lit 0)) =
      .ok ⟨true,a,b.state.memory⟩ := rfl
  have keep : runOp policy a b.state.memory (.compactKeep 3 5) = .ok ⟨true,t,b.state.memory⟩ := rfl
  have move : runOp policy t b.state.memory (.move 4 5) = .ok ⟨true,l.answer b.state w 0,b.state.memory⟩ := rfl
  have next_ := ((e.continue_ l 0 tail_).before (jump (e.body.site 17))).before (step (e.body.site 16) move)
  exact (next_.before (step (e.body.site 15) keep)).before (step (e.body.site 14) zero)

theorem Certificate.settle (e : Certificate p q) (l : Layout) (b : Pair) (matching : v ≠ 0)
    (call_ : e.h.disposed policy b ok d m)
    (tail_ : Returns p policy fuel ⟨q,if ok then 23 else 19,
        l.answer (b.state.update d) ⟨kept,gaps+1,b.earlier,xs⟩ v⟩ d.memory tag fields after) :
    Returns p policy (m+fuel+3) ⟨q,14,l.pair kept gaps xs b (some v)⟩
      b.state.memory tag fields after := by
  let a := l.pair kept gaps xs b (some v)
  have match_ : runOp policy a b.state.memory (.cmp .eq (.reg 6) (.lit 0)) =
      .ok ⟨false,a,b.state.memory⟩ := by
    rw [← show IR.Cmp.eq.eval v 0 = false by simpa [IR.Cmp.eval] using matching]
    rfl
  have done_ := e.h.dispose.call (s:=a) (e.body.site 22) rfl call_ (Nat.le_refl 2) rfl tail_
  exact ((done_.before (jump (e.body.site 18))).before (step (e.body.site 14) match_)).extend (by omega)

theorem Certificate.interrupted (e : Certificate p q) (l : Layout) (a : Context)
    (kept : Array Value) (gaps : Nat) (x : Value) (xs : List Value) (v : UInt64) :
    Returns p policy (2*xs.length+9) ⟨q,19,l.answer a ⟨kept,gaps,x,xs⟩ v⟩ a.memory false
      (frameSlots l.cap (kept.toList ++ x :: xs) a) a.memory := by
  let c : Cursor := ⟨kept.push x,gaps,xs⟩
  let t := l.slots a c none none (some v)
  have keep : runOp policy (l.answer a ⟨kept,gaps,x,xs⟩ v) a.memory (.compactKeep 3 5) =
      .ok ⟨true,t,a.memory⟩ := rfl
  have clear : runOp policy t a.memory (.drop 6) = .ok ⟨true,l.slots a c,a.memory⟩ := clearWord (v:=v) rfl
  have close_ := (e.close (policy:=policy) l a c false).before (jump (e.body.site 21))
  have done_ := (close_.before (step (e.body.site 20) clear)).before (step (e.body.site 19) keep)
  simpa [c,Core.Compaction.contents,List.append_assoc] using done_

end Vive.Core.Reference.Library.VectorDedup.Adjacent
