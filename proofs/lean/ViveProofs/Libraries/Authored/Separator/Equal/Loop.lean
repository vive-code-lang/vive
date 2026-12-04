-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Move
import ViveProofs.Libraries.Authored.Separator.Equal.Prepare

/-! The generated key comparator decides each delimiter
    exactly. Every miss reaches the next mathematical probe,
    and a hit or exhaustion advances to the public finish. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

variable (g : Reader rs ty p q) {ctx : Context}
abbrev chosen (g : Reader rs ty p q) (ctx : Context) (u : Probe) := g.key.same u.item ctx.needle
private theorem querySite (back : Bool) :
    q.code[askPC back]?=some (.step (.call g.equal.name [] [6,2,17] []) (answerPC back) (answerPC back)) := by
  cases back
  · exact g.body.site 12
  · exact g.body.site 23
private def pair (ctx : Context) (u : Probe) (v : UInt64) := #[some (Value.reference u.item),some ctx.key,word v]
private theorem restore (u : Probe) (v : Bool) :
    restoreArgs (moveArgs (ctx.ready u true) [6,2,17]) [6,2,17] (pair ctx u (StructuralKeys.bit v))=ctx.ready u v := by
  simp [restoreArgs,moveArgs,Context.ready,Context.work,Context.layout,Context.slots,Array.set!_eq_setIfInBounds,pair]
  cases v <;> rfl
private theorem compare_ (t : Probe) (valid : ctx.valid t.bounds g.key)
    (next : runAt p q t.bounds (answerPC t.back) (ctx.ready t (chosen g ctx t)) true out) :
    runAt p q t.bounds (askPC t.back) (ctx.ready t true) true out := by
  obtain ⟨_,_,ran,yes⟩ := g.equal.cert.meaning t.bounds.source.policy t.bounds.source.mem t.item ctx.needle
    (valid.2 _ t.valid) valid.1
  change _=StructuralKeys.bit (chosen g ctx t) at yes
  rw [yes] at ran
  have pass : ([6,2,17].map fun i=>(ctx.ready t true)[i]!).toArray=pair ctx t 1 := rfl
  obtain ⟨_,more⟩ := next
  have step_ := g.equal.call (querySite g t.back) pass ran (Nat.le_refl 3) (restore t _) more
  exact ⟨_,step_⟩
private theorem advance (s : Scan) (h : s.live) :
    s.step (ctx.pred g.key) h=(s.probe h).next (chosen g ctx (s.probe h)) := by
  have eq (v : Bool) : (StructuralKeys.bit v != 0)=v := by cases v <;> rfl
  change (s.probe h).next (StructuralKeys.bit _ != 0)=_
  rw [eq];rfl
theorem loop (g : Reader rs ty p q) (ctx : Context) (s : Scan) (v : ctx.valid s.bounds g.key)
    (match_ : s.hit=false) (last_ : ¬s.bounds.last) :
    runAt p q s.bounds (loc s.back) (ctx.current s) true (ctx.out (s.run (ctx.pred g.key))) := by
  let f := ctx.pred g.key
  change runAt _ _ _ _ _ _ (ctx.out (s.run f))
  by_cases h : s.live
  · let t := s.probe h
    have imp := advance (ctx:=ctx) g s h
    have finish_ := s.smaller f h
    let u := s.step f h
    have body : runAt p q s.bounds (answerPC t.back) (ctx.ready t (chosen g ctx t)) true (ctx.out (u.run f)) := by
      cases yes : chosen g ctx t
      · have e : u=t.next false := by exact imp.trans (congrArg t.next yes)
        have none : u.hit=false := by rw [e];rfl
        have next := loop g ctx u v none last_
        have path : link p q s.bounds (answerPC t.back) (ctx.ready t false) (loc u.back) (ctx.current u) := by
          rw [e]; exact rejected (t:=t) (ctx:=ctx) g
        exact next.before path
      · have e : u=t.next true := by exact imp.trans (congrArg t.next yes)
        have stop : u.stopped := by left;rw [e];rfl
        rw [Scan.run,dif_neg (show ¬u.live from fun k=>k stop)]
        have done := close (ctx:=ctx) g stop
        have path : link p q s.bounds (answerPC t.back) (ctx.ready t true) 26 (ctx.emit u) := by rw [e];exact accepted (t:=t) (ctx:=ctx) g
        exact done.before path
    rw [Scan.run,dif_pos h]
    exact (compare_ g t v body).before (question g h)
  · have stop : s.stopped := Decidable.byContradiction h
    have e : s.pos=s.bounds.bound s.back := by rcases stop with x|x|x <;> simp_all
    rw [Scan.run,dif_neg h]
    exact (close g stop).before (exhausted g match_ e)
termination_by s.measure
decreasing_by exact s.smaller _ h

private theorem openView (g : Reader rs ty p q) (b : Bounds) (v : b.active) :
    let d := b.back ctx.other
    link p q b (if d then 19 else 9) (begin_ ctx b) (loc d) (ctx.current (Scan.start b ctx.other v)) := by
  let d := b.back ctx.other
  change link p q b _ (ctx.work b d (b.point d) false) (loc d) (pre ctx b d (b.point d))
  change link p q b (if d then 19 else 9) _ _ _
  cases d
  · change link p q b 9 _ 10 _
    exact ⟨1,fun _=>step (g.body.site 9) open_⟩
  · exact ⟨0,fun _=>rfl⟩
theorem started (b : Bounds) (v : b.active) (ready : ctx.valid b g.key) :
    runAt p q b 0 (ctx.start b) true (ctx.out (turn b (ctx.pred g.key) ctx.other v)) := by
  let s := Scan.start b ctx.other v
  let f := ctx.pred g.key
  change runAt p q b _ _ _ (ctx.out (s.run f))
  have path := setup (ctx:=ctx) g v
  by_cases last : b.last
  · rw [if_pos last] at path
    have stop : s.stopped := .inr (.inl last)
    rw [Scan.run,dif_neg (show ¬s.live from fun k=>k stop)]
    exact (close g stop).before (path.trans (whole g))
  · rw [if_neg last] at path
    exact (loop g ctx s ready rfl last).before (path.trans ((choose g).trans (openView g b v)))
end Splitting.Equal

end ViveProofs.Libraries.Authored
