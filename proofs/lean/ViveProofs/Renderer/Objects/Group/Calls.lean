-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.States

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Group (enter leave)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable {f g : Member p u} {site : C.Objects.Group.Invocation} {xs : List Nat} {y n pc : Nat}
variable (typed : Core.Typing.WellTyped p root notes)

private theorem ordinary (g : Member p u) : g.proc.decl.nativeLeaf.isSome = false := by
  have local_ := g.layout.2.2.2.1
  cases leaf : g.proc.decl.nativeLeaf <;> simp_all

private theorem find (g : Member p u) : Machine.findProc p g.key.1 = .ok g.proc := by rw [Machine.findProc,g.found]

include typed in
theorem call (e : Edge f g (alignments im.all) site xs y n) (ins : invocation e pc) (safe : e.permits pc) (known : g ∈ im.all)
    (cur : Current im notes policy base m f init pc s c ls) (prev : Stack im notes policy base m f init ks ls) :
    ∃ src tgt, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      C.Objects.Group.invoke id (C.Objects.Machine.parse u) f.worker c m.regions ls site g.worker.signed = some tgt ∧ Together im notes policy base src tgt := by
  unfold invocation at ins
  obtain ⟨parents,open_⟩ := e.opened (s := s)
  have input := cur.typed.arguments typed (concrete im) ins open_ (source g)
  obtain ⟨args,given,store,frozen⟩ := gather e input cur.store cur.frozen
  let target := C.Objects.Machine.inherit args ++ Array.replicate g.worker.worker.locals.length none
  have fresh : Current im notes policy base m g (child e s) 0 (child e s) target (saved e c :: ls) :=
    ⟨known,.enter typed (.call cur.typed.position.reached ins g.found g.body) input,.entry,frame g store,frozen.bind,freshFields g store⟩
  refine ⟨_,_,?_,?_,.active fresh (.push e ins safe cur open_ prev)⟩
  · simp [Machine.advance,ins,open_,find,ordinary,Machine.frame,pure,Except.pure,bind,Except.bind,child,parent]
  · simp [enter,C.Objects.Group.invoke,e.called,g.parsed,e.routes,given,C.Objects.Machine.initial,g.layout.1,target,saved]

include typed in
private theorem resume (e : Edge f g (alignments im.all) site xs y n) (ins : invocation e pc) (safe : e.permits pc)
    (before : Current im notes policy base m f init pc s c ls)
    (open_ : prepareCall s xs [] = .ok (some (Transfers.enter s e.plan,parents)))
    (earlier : Stack im notes policy base m f init ks ls)
    (cur : Current im notes policy base m g (child e s) ret out values (saved e c :: ls)) (point : g.proc.code[ret]? = some (.ret ok)) :
    ∃ next, Machine.advance p policy ⟨g.proc,ret,out⟩ (parent e pc s parents :: ks) m = .ok next ∧
      Together im notes policy base next (leave ok values m.regions (saved e c :: ls)) := by
  have full := before.typed.call typed (dispatch im) (concrete im) ins open_ (source g) (ordinary g)
    (by unfold Typed.Literals; intros; trivial)
  have act := full.2 _ (.refl _) ok out ⟨ret,cur.typed,point⟩
  have hist := before.history.call ins open_ (source g) cur.history point
  have st := regain e open_ (e.retains cur.history) before.store cur.store
  let locals := restoreArgs (moveArgs s xs) xs (restoreParents parents out)
  have cont : Current im notes policy base m f init (if ok then y else n) locals
      (C.Objects.Group.restore c values (e.plan.map route)) ls :=
    ⟨before.member,act,hist,st,regainPointers e before.frozen cur.frozen safe ok,
      regainFields e open_ (e.retains cur.history) before.store before.fields safe ok⟩
  have at_ : site.exit ok = C.label (if ok then y else n) := by cases ok <;> first | exact e.failure | exact e.success
  simp only [leave,saved,at_]
  refine ⟨_,?_,.active cont earlier⟩
  simp [Machine.advance,point,parent,locals,pure,Except.pure]

include typed in
theorem returned (cur : Current im notes policy base m f init pc s c ls) (st : Stack im notes policy base m f init ks ls)
    (point : f.proc.code[pc]? = some (.ret ok)) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Together im notes policy base next (leave ok c m.regions ls) := by
  cases st with
  | root =>
    refine ⟨_,?_,.done (cur.typed.outputs typed point) cur.store⟩
    simp [Machine.advance,point,pure,Except.pure]
  | push e ins safe before open_ earlier => exact resume typed e ins safe before open_ earlier cur point

end ViveProofs.Renderer.Objects.Group
