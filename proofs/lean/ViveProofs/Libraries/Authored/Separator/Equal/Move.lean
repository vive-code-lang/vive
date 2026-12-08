-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Source
import ViveProofs.Libraries.Authored.Separator.Equal.Close

/-! A direct equality lookup reaches the comparator with
    exactly the same resident as the caller-driven probe.
    A match transfers to finish, and a miss advances. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

variable {p : Checked} {q : CheckedProc} {ctx : Context} {s : Scan} {t : Probe} (g : Reader rs ty p q)
local notation "L" => link p q
private def get (d : Bool) := if d then 21 else 10
include g
private theorem found : L t.bounds (get t.back) (pre ctx t.bounds t.back t.index)
    (askPC t.back) (ctx.ready t true) := by
  have fetch := item (ctx:=ctx) t
  cases d : t.back <;> rw [d] at fetch
  · change L _ 10 _ 12 _
    exact ⟨2,fun _=>(step (g.body.site 10) fetch).trans (step (g.body.site 11) (enable t))⟩
  · change L _ 21 _ 23 _
    exact ⟨2,fun _=>(step (g.body.site 21) fetch).trans (step (g.body.site 22) (enable t))⟩
private theorem backward (ok : s.bounds.low<s.pos) :
    L s.bounds 19 (pre ctx s.bounds true s.pos) 21 (pre ctx s.bounds true (s.pos-1)) := by
  have ok_ := check (ctx:=ctx) _ s.valid.2
  rw [decide_eq_true ok] at ok_
  exact ⟨2,fun _=>(step (g.body.site 19) ok_).trans (step (g.body.site 20) (prior _ ok))⟩
theorem question (h : s.live) : L s.bounds (loc s.back) (ctx.current s) (askPC s.back) (ctx.ready (s.probe h) true) := by
  have got : L s.bounds (get s.back) (pre ctx s.bounds s.back s.pending) (askPC s.back) (ctx.ready (s.probe h) true) :=
    found (t:=s.probe h) g
  change L _ _ (pre ctx s.bounds s.back s.pos) _ _
  cases d : s.back <;> simp only [Scan.pending,d,Bool.false_eq_true,↓reduceIte] at got
  · exact got
  · have lt := s.progress h
    simp [Scan.rem,d] at lt
    exact (backward g (by omega)).trans got
theorem exhausted (no : s.hit=false) (end_ : s.pos=s.bounds.bound s.back) :
    L s.bounds (loc s.back) (ctx.current s) 26 (ctx.emit s) := by
  change L _ _ (pre ctx s.bounds s.back s.pos) _ _
  cases d : s.back
  · have pos : s.pos=s.bounds.high := by simpa [Bounds.bound,d] using end_
    have close_ := fromFront (ctx:=ctx) (s:=s) g
    rw [d,no,pos] at close_
    rw [pos]
    have link : L s.bounds 10 (pre ctx s.bounds false s.bounds.high) 17 (pre ctx s.bounds false s.bounds.high) :=
      ⟨1,fun _=>step (g.body.site 10) boundary⟩
    exact link.trans close_
  · have pos : s.pos=s.bounds.low := by simpa [Bounds.bound,d] using end_
    have ok_ := check (ctx:=ctx) _ s.valid.2
    rw [decide_eq_false (by omega : ¬s.bounds.low<s.pos)] at ok_
    have eq : ctx.emit s=pre ctx s.bounds true s.pos := by unfold Context.emit;rw [d,no];rfl
    have link : L s.bounds 19 (pre ctx s.bounds true s.pos) 39 (ctx.emit s) := by
      rw [eq];exact ⟨1,fun _=>step (g.body.site 19) ok_⟩
    exact link.trans (fromBack g false)
omit g in
private theorem release (yes : Bool) : runOp t.bounds.source.policy (ctx.ready t yes) t.bounds.source.mem (.drop 6)=
    .ok ⟨true,ctx.located t yes,t.bounds.source.mem⟩ := by
  have loan : liveAt (ctx.ready t yes) 6=.ok (.reference t.item) := rfl
  simp only [runOp,loan,Reference.release,bind,Except.bind,pure,Except.pure];rfl
omit g in
private theorem test (yes : Bool) : runOp t.bounds.source.policy (ctx.located t yes) t.bounds.source.mem (.cmp .eq (.reg 17) (.lit 0))=
    .ok ⟨!yes,ctx.located t yes,t.bounds.source.mem⟩ := by cases yes <;> rfl
private def position (back yes : Bool) := if back then (if yes then 41 else 19) else (if yes then 17 else 15)
private theorem done (yes : Bool) :
    L t.bounds (answerPC t.back) (ctx.ready t yes) (position t.back yes) (ctx.located t yes) := by
  have a := release (t:=t) (ctx:=ctx) yes
  have b := test (t:=t) (ctx:=ctx) yes
  refine ⟨2,fun n=>?_⟩
  cases t.back
  · have go := (step (p:=p) (n:=n+1) (g.body.site 13) a).trans (step (g.body.site 14) b)
    cases yes <;> exact go
  · have go := (step (p:=p) (n:=n+1) (g.body.site 24) a).trans (step (g.body.site 25) b)
    cases yes <;> exact go
theorem accepted : L t.bounds (answerPC t.back) (ctx.ready t true) 26 (ctx.emit (t.next true)) := by
  apply (done g true).trans
  cases d : t.back
  · have end_ := fromFront (ctx:=ctx) (s:=t.next true) g
    have e : ctx.located t true=ctx.work t.bounds t.back t.index true (window t.bounds) := by simp [Context.located,root,d]
    rw [e];exact end_
  · have e : ctx.located t true=ctx.emit (t.next true) := by simp [Context.located,root,d,Context.emit,Probe.next]
    rw [e];exact fromBack (s:=t.next true) g true
theorem rejected : L t.bounds (answerPC t.back) (ctx.ready t false) (loc t.back) (ctx.current (t.next false)) := by
  apply (done g false).trans
  change L t.bounds _ (pre ctx t.bounds t.back t.index) _ (pre ctx t.bounds t.back (if false || t.back then t.index else t.index+1))
  cases t.back
  · exact ⟨2,fun _=>(step (g.body.site 15) (forward _)).trans (jump (g.body.site 16))⟩
  · exact ⟨0,fun _=>rfl⟩
end Splitting.Equal

end ViveProofs.Libraries.Authored
