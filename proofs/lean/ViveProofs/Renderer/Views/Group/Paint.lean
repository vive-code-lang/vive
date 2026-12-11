-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Available
import ViveProofs.Renderer.Views.Paint.Machine
import ViveProofs.Renderer.Views.Paint.Opening

/-! Capture the non-index operands at entry to the fast fill.
    Changing the cursor slot preserves their values in the
    projection of the ordinary loop. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Workers (WordVal)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions}

private theorem savedWord (cur : Current im notes policy scope m f start pc s cs loc) (h : Captured f arg) :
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
    rw [eq,entrySlots,Array.getElem?_append_left valid] at same
    exact ⟨n,by simpa only [readArg,liveAt,same] using read⟩

private theorem stable (h : Storage len m s cs locs) [Named locs vars] (read : readArg s arg = .ok n) (ok : steady vars i arg expr) :
    ∀ x, WordVal (C.Views.lookup vars (Paint.slot cs i x)) expr n := by
  intro x
  unfold steady at ok
  split at ok
  · cases ok; cases read; exact eval_literal (word_range _)
  · obtain ⟨key,ne⟩ := ok
    apply Renderer.Views.cell key
    simpa [C.Views.readWord,Paint.slot,Ne.symm ne] using h.wideWord key read
  · contradiction

theorem paint (cur : Current im notes policy scope m f start pc s cs loc) (ok : PaintCheck f t i arg)
    (read : readArg s (.reg i) = .ok x) (upper : readArg s arg = .ok n) :
    CountedLoop.Follows (C.Views.Program.ordinary resolve f.worker ⟨t.fallback,cs,m.regions⟩ ls)
      (C.Views.Program.openPaint resolve f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable t) := by
  obtain ⟨key,put,field,apart,limit_,color,min_,_⟩ := ok.operands
  let vars := f.worker.vars
  have idx := cur.storage.wideWord key read
  have projected := Paint.retain idx
  obtain ⟨b,get⟩ := savedWord cur ok.ready
  have high := stable cur.storage upper limit_
  have byte := stable cur.storage get color
  obtain ⟨k,d,bound,view,_⟩ := viewRetained cur ok.view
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
  apply Paint.opening
  rw [Paint.permission (Renderer.Views.cell key idx) l v c min_]
  by_cases eligible : Paint.accept t x n b d
  · let j := Paint.task t x n b d
    have eq : j.stop = n := (Paint.exactBounds eligible).2
    have captures : Paint.Captures j vars cs i :=
      ⟨key,Paint.bound idx,by rw [eq]; exact high,length,target,byte,by rw [eq]; exact eligible.2.2.2.2.1,eligible.2.2.2.2.2⟩
    have small : x.toNat ≤ j.stop.toNat := eq ▸ Nat.le_of_lt eligible.2.1
    refine .inr ⟨j,by rw [if_pos eligible],ok.route,i,⟨ok.path,captures,small,by simp [C.Views.Paint.Job.begin]⟩,?_⟩
    change (⟨t.fallback,Paint.slot cs i x,m.regions⟩ : C.Views.Frame) = _
    rw [projected]
  · exact .inl (by rw [if_neg eligible])

end ViveProofs.Renderer.Views.Group
