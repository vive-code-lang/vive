-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States

/-! Enter the worker named by the actual C invocation, or take the
    refusal edge at the same preflight. Returning in either status
    recovers the saved parent slots in the shared current heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
open C.Views.Call (Site)
variable {p : Checked} {unit : C.TranslationUnit} {im : Image p root sym unit}
variable {f g : Member p unit.definitions} {scope : Addresses} {m initial : Memory}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {y n pc : Nat}
variable (typed : Core.Typing.WellTyped p root notes)

private theorem localBody (g : Member p texts) : g.proc.decl.nativeLeaf.isSome = false := by
  have h := g.layout.2.2.2.2
  cases ht : g.proc.decl.nativeLeaf <;> simp_all

private theorem calleeName (g : Member p texts) : Machine.findProc p g.key.1 = .ok g.proc := by
  rw [Machine.findProc,g.found]

include typed in
theorem invoking (b : Bridge f g site xs ws y n) (ins : Invocation b pc) (member : g ∈ im.all)
    (cur : Current im notes policy scope m f start pc s c) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) :
    ∃ src tgt, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      C.Views.Program.enter (C.Views.Program.resolve unit.definitions) site f.worker c m.regions ls = some tgt ∧
      Related im notes policy scope initial src tgt := by
  unfold Invocation at ins
  have ready := windows typed cur.typed ins
  rcases preflight b cur.storage ready with ⟨reject,no⟩ | ⟨accept,valid,parents,got⟩
  · cases ws with
    | nil => cases no
    | cons w ws =>
      let state : Current im notes policy scope m f start n s c :=
        ⟨cur.member,b.continuation.2,cur.typed.preflight typed (dispatch im) ins no,.windowRefused cur.history ins no,cur.normalized,cur.storage,cur.permits⟩
      refine ⟨_,_,?_,?_,.next state stack edits⟩
      · simp [Machine.advance,ins,no,pure,Except.pure,bind,Except.bind]
      · simp [C.Views.Program.enter,reject,b.refused]
  · have inputs := cur.typed.arguments typed (concrete im) ins got (source g)
    obtain ⟨args,given,st,access_⟩ := gather b inputs ready valid cur.storage
    let target := args ++ Array.replicate g.worker.locals.length none
    have fresh : Current im notes policy scope m g (input b s) 0 (input b s) target :=
      ⟨member,startLabel g,.enter typed (.call cur.typed.position.reached ins g.found g.body) inputs,.entry,
        C.Views.Normalized.initial g.params st.size,frameEntry g.layout st,fun r i h => cur.permits r i (access_ r i (initialFootprint st.size h))⟩
    refine ⟨_,_,?_,?_,.next fresh (.push b ins cur got stack) edits⟩
    · simp [Machine.advance,ins,got,calleeName,localBody,Machine.frame,pure,Except.pure,bind,Except.bind,input,parked]
    · have call : C.Views.Program.resolve unit.definitions site.symbol = some g.worker := by rw [←b.named,g.resolved]
      simp [C.Views.Program.enter,accept,call,b.placed,given,C.Views.initial,g.layout.1,target,saved]

include typed in
private theorem resume (b : Bridge f g site xs ws y n) (ins : Invocation b pc)
    (before : Current im notes policy scope m f start pc s c)
    (opened : prepareCall s xs ws = .ok (some (Transfers.enter s b.plan,parents)))
    (earlier : Stack im notes policy scope m f start ks ls)
    (cur : Current im notes policy scope m g (input b s) ret out dest)
    (point : g.proc.code[ret]? = some (.ret ok)) (edits : Confined scope initial m) :
    ∃ src, Machine.advance p policy ⟨g.proc,ret,out⟩ (parked b pc s parents :: ks) m = .ok src ∧
      Related im notes policy scope initial src (C.Views.Program.leave ok dest m.regions (saved b c :: ls)) := by
  have full := before.typed.call typed (dispatch im) (concrete im) ins opened (source g) (localBody g)
    (by unfold Typed.Literals; intros; trivial)
  have act := full.2 _ (.refl _) ok out ⟨ret,cur.typed,point⟩
  have hist := before.history.call ins opened (source g) cur.history point
  obtain ⟨st,use_⟩ := regain b opened (retains b cur.history) before.storage cur.storage before.permits cur.permits
  let parent : Current im notes policy scope m f start (if ok then y else n) (restored s xs parents out)
      (C.Views.Call.restore c dest b.routes) :=
    ⟨before.member,by cases ok <;> first | exact b.continuation.2 | exact b.continuation.1,act,hist,C.Views.Normalized.restore before.normalized b.placed,st,use_⟩
  have dst : site.toInvocation.exit ok = C.label (if ok then y else n) := by
    cases ok <;> first | exact b.no | exact b.yes
  simp only [C.Views.Program.leave,saved,dst]
  refine ⟨_,?_,.next parent earlier edits⟩
  simp [Machine.advance,point,parked,restored,pure,Except.pure]

include typed in
theorem returning (cur : Current im notes policy scope m f start pc s c)
    (stack : Stack im notes policy scope m f start ks ls) (point : f.proc.code[pc]? = some (.ret ok))
    (edits : Confined scope initial m) :
    ∃ src, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      Related im notes policy scope initial src (C.Views.Program.leave ok c m.regions ls) := by
  cases stack with
  | root =>
    refine ⟨_,?_,.done (cur.typed.outputs typed point) cur.storage edits⟩
    simp [Machine.advance,point,pure,Except.pure]
  | push b at_ before opened older => exact resume typed b at_ before opened older cur point edits

end ViveProofs.Renderer.Views.Group
