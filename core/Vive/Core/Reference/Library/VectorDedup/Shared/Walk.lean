-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Shared.Compact

/-! Commit a distinct survivor, or settle a duplicate and keep the same survivor. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine
open Adjacent (edge routed resumeEdge)

namespace Compact
variable (g : Certificate p q) (l : Layout)
include g

theorem advance (side : Bool)
    (rest : Returns p pol fuel ⟨q,11,l.live a ⟨kept.push x,gaps,y,xs⟩⟩ a.memory ok out m) :
    Returns p pol (fuel+6) ⟨q,pc side+8,l.pair a ⟨kept,gaps,x,xs⟩ y (some 0)⟩ a.memory ok out m := by
  let w := Window.mk kept gaps x xs
  let next := Window.mk (kept.push x) gaps y xs
  let s := l.pair a w y (some 0)
  let t := l.pair a w y
  let u := l.frame a (next.cursor 1) none (some y)
  have different : runOp pol s a.memory (.cmp .eq (.reg 2) (.lit 0)) = .ok ⟨true,s,a.memory⟩ := rfl
  have drop_ : runOp pol s a.memory (.drop 2) = .ok ⟨true,t,a.memory⟩ := drop_word (v:=0) rfl
  have keep : runOp pol t a.memory (.compactKeep 3 4) = .ok ⟨true,u,a.memory⟩ := rfl
  have move : runOp pol u a.memory (.move 5 4) = .ok ⟨true,l.live a next,a.memory⟩ := rfl
  have moved := (rest.before (jump (g.body.site 45))).before (step (g.body.site 44) move)
  have resumed := (moved.before (step (g.body.site 43) keep)).before (step (g.body.site 42) drop_)
  have site : q.code[pc side+8]? = some (.step (.cmp .eq (.reg 2) (.lit 0)) (pc side+9) (pc side+10)) := by
    cases side <;> exact g.body.site _
  have skip : q.code[pc side+9]? = some (.jump 42) := by cases side <;> exact g.body.site _
  exact (resumed.before (jump skip)).before (step site different)

theorem duplicate (side : Bool) (v : UInt64) (same : v ≠ 0)
    (rest : Returns p pol fuel ⟨q,pc side+14,l.pair a w y⟩ a.memory ok out m) :
    Returns p pol (fuel+3) ⟨q,pc side+8,l.pair a w y (some v)⟩ a.memory ok out m := by
  let s := l.pair a w y (some v)
  have matched : runOp pol s a.memory (.cmp .eq (.reg 2) (.lit 0)) = .ok ⟨false,s,a.memory⟩ := by
    rw [←show IR.Cmp.eq.eval v 0 = false by simpa [IR.Cmp.eval] using same]
    rfl
  have drop_ : runOp pol s a.memory (.drop 2) = .ok ⟨true,l.pair a w y,a.memory⟩ := drop_word (v:=v) rfl
  have site : q.code[pc side+8]? = some (.step (.cmp .eq (.reg 2) (.lit 0)) (pc side+9) (pc side+10)) := by
    cases side <;> exact g.body.site _
  have clear : q.code[pc side+10]? = some (.step (.drop 2) (pc side+11) (pc side+11)) := by
    cases side <;> exact g.body.site _
  have skip : q.code[pc side+11]? = some (.jump (pc side+14)) := by cases side <;> exact g.body.site _
  exact ((rest.before (jump skip)).before (step clear drop_)).before (step site matched)

theorem settle (side : Bool) (dispose : g.h.disposed pol a y tag b n)
    (rest : Returns p pol fuel ⟨q,if tag then pc (!side) else pc side+12,
      l.live b ⟨kept,gaps+1,x,xs⟩⟩ b.memory ok out m) :
    Returns p pol (n+fuel+2) ⟨q,pc side+14,l.pair a ⟨kept,gaps,x,xs⟩ y⟩ a.memory ok out m := by
  let s := l.pair a ⟨kept,gaps,x,xs⟩ y
  let t := l.live b ⟨kept,gaps+1,x,xs⟩
  have resume_ : Returns p pol (fuel+1) ⟨q,if tag then pc side+15 else pc side+12,t⟩ b.memory ok out m := by
    cases tag
    · exact rest.extend (by omega)
    · cases side
      · exact rest.extend (by omega)
      · exact rest.before (jump (g.body.site 41))
  have site : q.code[pc side+14]? = some (.step (.call g.h.dispose.name [] [1,5] [])
      (pc side+15) (edge g.h.mayRefuse (pc side+15) (pc side+12))) := by
    cases side <;> exact g.body.site _
  exact (g.h.dispose.call (s:=s) site rfl dispose.2 (Nat.le_refl 2) rfl
    (resumeEdge dispose.1 resume_)).extend (by omega)

theorem interrupted (side : Bool) (a : State) (kept : Array Value) (gaps : Nat) (x : Value) (xs : List Value) :
    Returns p pol (2*xs.length+8) ⟨q,pc side+12,l.live a ⟨kept,gaps,x,xs⟩⟩ a.memory false
      (slots l.cap (kept.toList ++ x::xs) a) a.memory := by
  let s := l.live a ⟨kept,gaps,x,xs⟩
  let c := Core.Compaction.mk (kept.push x) gaps xs
  have keep : runOp pol s a.memory (.compactKeep 3 4) = .ok ⟨true,l.frame a c,a.memory⟩ := rfl
  have finish_ := close (pol:=pol) g l c a false
  have site : q.code[pc side+12]? = some (.step (.compactKeep 3 4) (pc side+13) (pc side+12)) := by
    cases side <;> exact g.body.site _
  have skip : q.code[pc side+13]? = some (.jump 7) := by cases side <;> exact g.body.site _
  have back := (finish_.before (jump skip)).before (step site keep)
  simpa [c,Core.Compaction.contents,List.append_assoc] using back

/-- The alternating compact loop starts with a live survivor and the
    previously committed prefix. No child runs after a refusal. -/
theorem walk (h : Walk g.h pol input a ok output b ticks) :
    ∀ (side : Bool) (kept : Array Value) (gaps : Nat) (x : Value) (xs : List Value), input = x::xs →
      Returns p pol (ticks+12*xs.length+8) ⟨q,pc side,l.live a ⟨kept,gaps,x,xs⟩⟩ a.memory ok
        (slots l.cap (kept.toList ++ output) b) b.memory := by
  induction h with
  | empty => intro _ _ _ _ _ eq;cases eq
  | last =>
    intro side kept gaps _ _ eq;cases eq
    exact last g l _ kept gaps _ side
  | @rejected a y x b n xs r =>
    intro side kept gaps _ _ eq;cases eq
    have done_ := compare g l side r (reject g l b kept gaps x y xs side)
    exact done_.extend (by simp only [List.length_cons];omega)
  | @distinct a y x b n xs ok ys c k r rest ih =>
    intro side kept gaps _ _ eq;cases eq
    have moved := advance g l side (ih false (kept.push x) gaps _ _ rfl)
    rw [show (kept.push x).toList ++ ys = kept.toList ++ x::ys by simp [List.append_assoc]] at moved
    exact (compare g l side r moved).extend (by simp only [List.length_cons];omega)
  | consumed r same dispose rest ih =>
    intro side kept gaps _ _ eq;cases eq
    have done_ := settle g l side dispose (ih (!side) kept (gaps+1) _ _ rfl)
    have match_ := duplicate g l side _ same done_
    exact (compare g l side r match_).extend (by simp only [List.length_cons];omega)
  | @interrupted a y x b v n d m xs r same dispose =>
    intro side kept gaps _ _ eq;cases eq
    have done_ := settle g l side dispose (interrupted g l side d kept (gaps+1) x xs)
    have match_ := duplicate g l side _ same done_
    exact (compare g l side r match_).extend (by simp only [List.length_cons];omega)

end Compact

end Vive.Core.Reference.Library.VectorDedup.Shared
