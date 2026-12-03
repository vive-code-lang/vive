-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Calls
import ViveProofs.Renderer.Objects.Group.Unwind
import ViveProofs.Renderer.Objects.Locals.Progress
import ViveProofs.Renderer.Objects.Progress

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (step)
open C.Objects.Machine (Block)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable (typed : Core.Typing.WellTyped p root notes)

include typed in
theorem progress (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (step (C.Objects.Machine.parse u) base f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  obtain ⟨_,_,ins,pos,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨stmt,found,rule⟩ := im.site cur.member (Typed.Calls.visited cur.typed.position.reached) pos
  simp only [step,found,C.Objects.Group.perform,id_eq]
  cases rule with
  | fault signed => exact fault st signed pos
  | call child known edge safe =>
    obtain ⟨next,_,go,entered,act⟩ := call typed edge pos safe known cur st
    refine ⟨next,go,?_⟩
    simpa only [entered,Option.getD_some] using act
  | @access op y n b h flow =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) h typed cur.typed pos im
    obtain ⟨vals,mem,read,kept,signal,edit⟩ := ObjectC.Locals.transfer cur.store cur.frozen h ran
    have pass := cur.frozen.update edit flow.1 (ObjectC.Locals.retained _) signal
    let parent : Current im notes policy base m f init (if out.ok then y else n) out.slots vals ls :=
      ⟨cur.member,next,.op cur.history pos ran,kept,pass.extend (flow.2 out.ok)⟩
    have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
    rw [label] at read
    simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
    simp only [read,Option.map_some',Option.getD_some]
    have step_ := Reference.Library.advance_step (p := p) (stack := ks) pos ran
    rw [mem] at step_
    exact ⟨_,step_,.active parent st⟩
  | atom free h =>
    cases ins with
    | fault => exact (Objects.noFault h).elim
    | ret flag =>
      rw [Objects.ret h]
      exact returned typed cur st pos
    | jump loc =>
      rw [Objects.jump h]
      let parent : Current im notes policy base m f init loc s c ls :=
        ⟨cur.member,cur.typed.jump typed (dispatch im) pos,.jump cur.history pos,cur.store,cur.frozen.extend free⟩
      refine ⟨_,?_,.active parent st⟩
      simp [Machine.advance,pos,pure,Except.pure]
    | step op y n =>
      obtain ⟨out,ran,next⟩ := Objects.active (m := m) (Objects.allowed h) typed (dispatch im) cur.typed pos
      obtain ⟨vals,read,kept,valid,changes⟩ := Objects.transfer cur.store cur.history typed cur.typed pos h ran
      have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
      rw [label] at read
      let parent : Current im notes policy base out.mem f init (if out.ok then y else n) out.slots vals ls :=
        ⟨cur.member,next,.op cur.history pos ran,kept,
          cur.frozen.update changes free.1 (fun _ h => free.2 out.ok (ObjectC.Locals.retained _ h)) (ObjectC.Locals.silent rfl)⟩
      simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
      simp only [read,Option.getD_some,C.Objects.Group.update]
      exact ⟨_,Reference.Library.advance_step pos ran,.active parent (st.after valid)⟩

end ViveProofs.Renderer.Objects.Group
