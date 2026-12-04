-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Code

/-! The equality loop delegates the actual subslice
    construction and budget update to the public finish
    worker after it has reached a stopped state. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

variable {ctx : Context} {s : Scan} (g : Reader rs ty p q)
local notation "op" => runOp s.bounds.source.policy
local notation "m" => s.bounds.source.mem
private theorem pack : op (ctx.emit s) m (.pack 8 clone)=.ok ⟨true,ctx.wrapped s,m⟩ := by
  simp [runOp,liveAt,clone,fields,Context.start,Context.begin_,Context.bounds,Context.wrapped,Context.called,
    Context.shell,Context.emit,Context.work,Context.layout,Context.slots,Bounds.role,Bounds.token,Scan.role,
    Array.set!_eq_setIfInBounds,List.mapM,List.mapM.loop,bit,val,Reference.Library.word,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem scan : op (ctx.wrapped s) m (.pack 5 fields)=.ok ⟨true,ctx.called s,m⟩ := by
  simp [runOp,liveAt,clone,fields,Context.start,Context.begin_,Context.bounds,Context.wrapped,Context.called,
    Context.shell,Context.emit,Context.work,Context.layout,Context.slots,Bounds.role,Bounds.token,Scan.role,
    Array.set!_eq_setIfInBounds,List.mapM,List.mapM.loop,bit,val,Reference.Library.word,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem restored :
    restoreArgs (moveArgs (ctx.called s) [0,5,1,4]) [0,5,1,4] #[some (view s.bounds),none,some s.out.role,some s.piece.descriptor]=
    ctx.finished s := by
  simp [restoreArgs,moveArgs,Context.called,Context.finished,Context.slots,Context.shell,Array.set!_eq_setIfInBounds]
include g
theorem close (h : s.stopped) : runAt p q s.bounds 26 (ctx.emit s) true (ctx.out s) := by
  have e : s.finish=⟨#[some (view s.bounds),some s.role,none,none],m,s.bounds.source.policy,0,true,
                       #[some (view s.bounds),none,some s.out.role,some s.piece.descriptor],m⟩ := by
    unfold Scan.finish;rw [if_pos h];rfl
  have ran := g.close.cert.executes s;rw [e] at ran
  have pass : ([0,5,1,4].map fun i=>(ctx.called s)[i]!).toArray=#[some (view s.bounds),some s.role,none,none] := rfl
  have end_ : Returns p s.bounds.source.policy 1 ⟨q,29,ctx.finished s⟩ m true (ctx.out s) m := ⟨_,ret (g.body.site 29),rfl⟩
  have next := g.close.call (g.body.site 28) pass ran (Nat.le_refl 4) restored end_
  exact ⟨_,next.before ((step (g.body.site 26) pack).trans (step (g.body.site 27) scan))⟩
omit g in
private theorem drop_ : op (ctx.work s.bounds s.back s.pos s.hit (window s.bounds)) m (.drop 7)=.ok ⟨true,ctx.emit s,m⟩ := by
  have src : liveAt (ctx.work s.bounds s.back s.pos s.hit (window s.bounds)) 7=.ok (window s.bounds) := rfl
  simp only [runOp,src,bind,Except.bind,pure,Except.pure]
  simp only [window,Reference.release];rfl
theorem fromFront : link p q s.bounds 17 (ctx.work s.bounds s.back s.pos s.hit (window s.bounds)) 26 (ctx.emit s) :=
  ⟨2,fun _=>(step (g.body.site 17) drop_).trans (jump (g.body.site 18))⟩
omit g in
private theorem end_ : op (ctx.emit s) m (.endLoans [7])=.ok ⟨true,ctx.emit s,m⟩ := rfl
theorem fromBack (hit : Bool) : link p q s.bounds (if hit then 46 else 42) (ctx.emit s) 26 (ctx.emit s) := by
  cases hit
  · exact ⟨2,fun _=>(step (g.body.site 42) end_).trans (jump (g.body.site 43))⟩
  · exact ⟨2,fun _=>(step (g.body.site 46) end_).trans (jump (g.body.site 47))⟩
end Splitting.Equal

end ViveProofs.Libraries.Authored
