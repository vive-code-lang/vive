-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Calls
import ViveProofs.Renderer.Objects.Group.Unwind
import ViveProofs.Renderer.Objects.Group.Access
import Vive.Core.Native.ObjectC.Partition.Transfer
import ViveProofs.Renderer.Objects.Locals.Progress
import ViveProofs.Renderer.Objects.Progress

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (step)
open C.Objects.Machine (Block)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable (typed : Core.Typing.WellTyped p root notes)

include typed in
private theorem primitive (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls)
    (free : retains im.all f pc (.step op y n)) (allowed : Objects.atomic op)
    (pos : f.proc.code[pc]? = some (.step op y n)) {b : Block}
    (matching : ∀ out, runOp policy s m op = .ok out → ObjectC.Machine.Follows (im.context f) base m c
      (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n) (b.eval (im.context f).vars c m.regions base)) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧ Together im notes policy base next
      (C.Objects.Group.update f.worker ls ((b.eval f.worker.worker.vars c m.regions base).getD .undefined)) := by
  obtain ⟨out,ran,next⟩ := Objects.active (m := m) allowed typed (dispatch im) cur.typed pos
  obtain ⟨vals,read,kept,valid,changes⟩ := matching _ ran
  have label : (if out.ok then C.label y else C.label n) = C.label (if out.ok then y else n) := by split <;> rfl
  rw [label] at read
  let parent : Current im notes policy base out.mem f init (if out.ok then y else n) out.slots vals ls :=
    ⟨cur.member,next,.op cur.history pos ran,kept,
      cur.frozen.update changes free.1.1 (fun _ h => free.1.2 out.ok (ObjectC.Locals.retained _ h)) (ObjectC.Locals.silent rfl),
      ObjectC.Partition.carry cur.fields free.2 ran changes⟩
  simp only [Image.context,Member.scope,ObjectC.Machine.scope] at read
  simp only [read,Option.getD_some,C.Objects.Group.update]
  exact ⟨_,Reference.Library.advance_step pos ran,.active parent (st.after valid)⟩

include typed in
theorem progress (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (step (C.Objects.Machine.parse u) base f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  obtain ⟨_,_,ins,pos,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨stmt,found,rule⟩ := located cur st pos
  simp only [step,found,C.Objects.Group.perform,id_eq]
  cases rule with
  | packed plan pass free =>
    exact primitive typed cur st free (supported pass) pos (fun _ ran => access cur st plan pass ran)
  | fault signed => exact fault st signed pos
  | call child known edge safe =>
    obtain ⟨next,_,go,entered,act⟩ := call typed edge pos safe known cur st
    refine ⟨next,go,?_⟩
    simpa only [entered,Option.getD_some] using act
  | @field op y stmt n form keep =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (Locals.editing form) typed cur.typed pos im
    obtain ⟨yes,mem,vals,stored,pending,pins,did⟩ := ObjectC.Partition.transfer (resolve := C.Objects.Machine.parse u)
      (code := f.worker) (ks := ls) form cur.store cur.fields cur.frozen ran
    have hist : Reference.History p policy f.proc init (if out.ok then y else n) out.slots := .op cur.history pos ran
    have advance := Reference.Library.advance_step (p := p) (stack := ks) pos ran
    simp only [yes,↓reduceIte] at next hist advance
    rw [mem] at advance
    let state : Current im notes policy base m f init y out.slots vals ls :=
      ⟨cur.member,next,hist,stored,pins.extend keep,pending⟩
    simp only [C.Objects.Group.perform,id_eq] at did
    rw [did]
    exact ⟨_,advance,.active state st⟩
  | @access op y n b h flow =>
    obtain ⟨out,ran,next⟩ := Locals.active (m := m) (Locals.ordinary h) typed cur.typed pos im
    obtain ⟨vals,mem,read,kept,signal,edit⟩ := ObjectC.Locals.transfer cur.store cur.frozen h ran
    have pass := cur.frozen.update edit flow.1.1 (ObjectC.Locals.retained _) signal
    let parent : Current im notes policy base m f init (if out.ok then y else n) out.slots vals ls :=
      ⟨cur.member,next,.op cur.history pos ran,kept,pass.extend (flow.1.2 out.ok),
        ObjectC.Partition.carry cur.fields flow.2 ran edit⟩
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
        ⟨cur.member,cur.typed.jump typed (dispatch im) pos,.jump cur.history pos,cur.store,cur.frozen.extend free.1,
          by rw [show ObjectC.Partition.phase f.aliases loc = _ from free.2]; exact cur.fields⟩
      refine ⟨_,?_,.active parent st⟩
      simp [Machine.advance,pos,pure,Except.pure]
    | step op y n =>
      exact primitive typed cur st free (Objects.allowed h) pos
        (fun _ ran => Objects.transfer cur.store cur.history typed cur.typed pos h ran)

end ViveProofs.Renderer.Objects.Group
