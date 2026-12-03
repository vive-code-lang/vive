-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Calls
import ViveProofs.Renderer.Objects.Progress

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (step)
open C.Objects.Machine (Block)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable (typed : Core.Typing.WellTyped p root notes)

include typed in
theorem progress (cur : Current im notes policy base m f init pc s c) (st : Stack im notes policy base m f init ks ls) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (step (C.Objects.Machine.parse u) base f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  obtain ⟨_,_,ins,pos,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨stmt,found,rule⟩ := im.site cur.member pos
  simp only [step,found]
  cases rule with
  | call child known edge =>
    obtain ⟨next,_,go,entered,act⟩ := call typed edge pos known cur st
    refine ⟨next,go,?_⟩
    simpa only [entered,Option.getD_some] using act
  | atom h =>
    cases ins with
    | fault => exact (Objects.noFault h).elim
    | ret flag =>
      rw [Objects.ret h]
      exact returned typed cur st pos
    | jump loc =>
      rw [Objects.jump h]
      let parent : Current im notes policy base m f init loc s c :=
        ⟨cur.member,cur.typed.jump typed (dispatch im) pos,.jump cur.history pos,cur.store⟩
      refine ⟨_,?_,.active parent st⟩
      simp [Machine.advance,pos,pure,Except.pure]
    | step op y n =>
      obtain ⟨out,ran,next⟩ := Objects.active (m := m) (Objects.allowed h) typed (dispatch im) cur.typed pos
      obtain ⟨vals,read,kept,valid⟩ := Objects.transfer cur.store cur.history typed cur.typed pos h ran
      have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
      rw [label] at read
      let parent : Current im notes policy base out.mem f init (if out.ok then y else n) out.slots vals :=
        ⟨cur.member,next,.op cur.history pos ran,kept⟩
      simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
      simp only [read,Option.getD_some,C.Objects.Group.update]
      exact ⟨_,Reference.Library.advance_step pos ran,.active parent (st.after valid)⟩

end ViveProofs.Renderer.Objects.Group
