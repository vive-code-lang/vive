-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Group.Relocate
import ViveProofs.Renderer.Views.Paint.Machine
import ViveProofs.Renderer.Views.Paint.Opening

/-! Capture the non-index operands at entry to the fast fill.
    Changing the cursor slot preserves their values in the
    projection of the ordinary loop. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Workers (WordVal)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}

private theorem savedWord (cur : Current im notes policy scope m f start pc s cs loc mode) (h : Captured f arg) :
    ∃ n, readArg s arg = .ok n := by
  cases h with
  | literal => exact ⟨_,rfl⟩
  | @kept i given kept =>
    obtain ⟨args,input,eq⟩ := cur.received
    obtain ⟨n,read⟩ := wordInput input given
    have same := kept.kept (cur.history.preserves kept) (kept.seed (.head [])) f.found
    have valid : i < args.size := by
      obtain ⟨_,hit,_⟩ := Result.bind_ok read
      exact (Array.getElem?_eq_some_iff.mp (Workers.live_cell hit)).1
    rw [eq,entrySlots_arg valid] at same
    exact ⟨n,by simpa only [readArg,liveAt,same] using read⟩

private theorem stable (cur : Current im notes policy scope m f start pc s cs loc mode)
    (read : readArg s arg = .ok n) (ok : steady f.worker.vars i arg expr) :
    ∀ x, WordVal (C.Views.lookup f.worker.vars (Paint.slot cs i x)) expr n := by
  intro x
  unfold steady at ok
  split at ok
  · cases ok; cases read; exact eval_literal (word_range _)
  · obtain ⟨key,ne⟩ := ok
    apply Renderer.Views.cell key
    simpa [C.Views.readWord,Paint.slot,Ne.symm ne] using cur.wideWord key read
  · contradiction

theorem paint (cur : Current im notes policy scope m f start pc s cs loc mode) (ok : PaintCheck f t i arg)
    (read : readArg s (.reg i) = .ok x) (upper : readArg s arg = .ok n) :
    Adjustment resolve arity (C.Views.Program.ordinary resolve f.worker ⟨t.fallback,cs,m.regions⟩ ls)
      (C.Views.Program.openPaint resolve f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable t) := by
  obtain ⟨key,put,field,apart,limit_,color,min_,_⟩ := ok.operands
  let vars := f.worker.vars
  have idx := cur.wideWord key read
  have projected := Paint.retain idx
  obtain ⟨b,get⟩ := savedWord cur ok.ready
  have high := stable cur upper limit_
  have byte := stable cur get color
  obtain ⟨k,d,bound,view,_,_,enc,back⟩ := viewRetained cur ok.view
  have at_ : k = ok.k := Option.some.inj (bound.symm.trans field)
  subst k
  have dst (z : UInt64) : C.Views.readView (Paint.slot cs i z) ok.k = some d := by
    simpa [C.Views.readView,Paint.slot,apart] using view
  have length (z : UInt64) : C.Views.getView vars (Paint.slot cs i z) t.view = some d := by
    simp [C.Views.getView,vars,field,dst]
  have target (z : UInt64) : C.Views.getView vars (Paint.slot cs i z) t.view true = some d := by
    simp [C.Views.getView,vars,put,dst]
  have l := high x
  have c := byte x
  have v := target x
  rw [projected] at l c v
  rw [C.Views.Program.openPaint,Paint.permission (Renderer.Views.cell key idx) l v c min_]
  by_cases eligible : Paint.accept t x n b d
  · let j := Paint.task t x n b d
    have eq : j.stop = n := (Paint.exactBounds eligible).2
    have captures : Paint.Captures j vars cs i :=
      ⟨key,Paint.bound idx,by rw [eq]; exact high,length,target,byte,by rw [eq]; exact eligible.2.2.2.2.1,eligible.2.2.2.2.2⟩
    obtain ⟨base,live⟩ := liveView enc back (by have := eligible.2.1; have := eligible.2.2.2.2.1; omega)
    have room : Paint.Room j := (Paint.exactBounds eligible).1
    have valid : ∀ k < j.count.toNat, (base.plus (j.start.toNat+k)).live m.regions :=
      fun _ lt => live.lives _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) room)
    obtain ⟨out,filled,_⟩ := Paint.memset live.ptr room valid
    obtain ⟨after,finish,path⟩ := Paint.replay (find:=resolve) (ks:=ls) captures ok.path room projected filled
    rw [if_pos eligible]
    dsimp only [j] at finish
    simp only [C.Views.Program.guarded,finish]
    have left := path.rest
    have test : f.worker.fetch j.plan.fallback = some (.branch t.condition ok.route.body t.exit) := ok.path.1
    rw [C.Views.Program.advance,test] at left
    exact .fused left
  · rw [if_neg eligible]
    exact .standard .same

end ViveProofs.Renderer.Views.Group
