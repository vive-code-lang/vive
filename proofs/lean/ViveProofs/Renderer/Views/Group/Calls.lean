-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States

/-! Enter the worker named by the actual C invocation, or take the
    refusal edge at the same preflight. Returning in either status
    recovers the saved parent slots in the shared current heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
open C.Views.Call (Site)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f g : Member p unit.definitions} {scope : Addresses} {m initial : Memory}
variable {site : Site} {xs : List Nat} {ws : List CallWindow} {y n pc : Nat}
variable (typed : Core.Typing.WellTyped p root notes)

private theorem localBody (g : Member p texts) : g.proc.decl.nativeLeaf.isSome = false := by
  have h := g.layout.2.2.2.2
  cases ht : g.proc.decl.nativeLeaf <;> simp_all

private theorem calleeName (g : Member p texts) : Machine.findProc p g.key.1 = .ok g.proc := by
  rw [Machine.findProc,g.found]

include typed in
theorem refusal {target : Endpoint p} (b : Bridge f target site xs ws y n)
    (ins : f.proc.code[pc]? = some (.step (.call target.key.1 [] xs ws) y n))
    (fetch : f.worker.fetch loc = some (.call site))
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (reject : site.rejected (C.Views.lookup f.worker.vars c) = some true)
    (no : prepareCall s xs ws = .ok none) :
    ∃ src tgt, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      C.Views.Program.enter (C.Views.Program.resolve unit.definitions) site f.worker c m.regions ls = some tgt ∧
      Related im notes policy scope initial src tgt := by
  cases ws with
  | nil => cases no
  | cons w ws =>
    have edge : site.refusal ∈ (C.Views.Block.call site).targets := by simp [C.Views.Block.targets]
    let state : Current im notes policy scope m f start n s c site.refusal :=
      ⟨cur.member,cur.gates,cur.received,b.refused,cur.trace.advance (cur.typed.preflight typed (dispatch im typed) ins no) (.windowRefused cur.history ins no) (.windowRefused ins),
        Loans.stay fetch edge cur.pins,cur.normalized,cur.storage,cur.permits,cur.ordinals.more cur.live fetch edge rfl (fun _ _ => rfl) (.windowRefused ins),cur.retain fetch edge rfl⟩
    refine ⟨_,_,?_,?_,.next state stack edits⟩
    · simp [Machine.advance,ins,no,pure,Except.pure,bind,Except.bind]
    · simp [C.Views.Program.enter,reject]

include typed in
theorem invoking (b : Bridge f g site xs ws y n) (ins : Invocation b pc)
    (fetch : f.worker.fetch loc = some (.call site)) (member : g ∈ im.all)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) :
    ∃ src tgt, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      C.Views.Program.enter (C.Views.Program.resolve unit.definitions) site f.worker c m.regions ls = some tgt ∧
      Related im notes policy scope initial src tgt := by
  unfold Invocation at ins
  have ready := windows typed cur.typed ins
  rcases preflight b cur.storage ready with ⟨reject,no⟩ | ⟨accept,valid,parents,got⟩
  · exact refusal typed b ins fetch cur stack edits reject no
  · simp only [representedBy] at got
    have inputs := cur.typed.arguments typed (concrete im typed) ins got (source g)
    obtain ⟨args,given,st,access_⟩ := gather b cur.pins inputs ready valid cur.storage
    obtain ⟨h,belongs,pick,form,test_⟩ := choice im member b.direct inputs st
    let target := C.Views.inherit args ++ Array.replicate h.worker.locals.length none
    have norm : C.Views.Normalized h.worker.params args := by
      rw [form.params]
      exact C.Views.Normalized.gather cur.normalized b.placed given
    have held : Storage h.worker.params.length m (Transfers.enter s b.plan) args := by rwa [form.params]
    have ok : Current im notes policy scope m h (input b s) 0 (input b s) target h.worker.entry := by
      refine ⟨belongs,test_,?_,startLabel h,.begin_ ?_,Loans.initial _ _ _,C.Views.Normalized.initial norm.inherited held.inherit.size,?_,?_,Renderer.Views.Ordinal.Tracking.begin_ _ _ _ _,Motion.entry h.motion (by rwa [form.proc]) held⟩
      · rw [form.proc]
        exact ⟨_,inputs,rfl⟩
      · rw [form.proc]
        exact .enter typed (.call cur.typed.position.reached ins g.found g.body) inputs
      · unfold input
        rw [←form.proc]
        exact frameEntry h.layout held.inherit
      · intro r i hit
        have initial := inheritedFootprint (initialFootprint held.inherit.size hit)
        rw [form.params] at initial
        exact cur.permits r i (access_ r i initial)
    refine ⟨_,_,?_,?_,.next ok (.push b ins fetch cur got stack form) edits⟩
    · simp [Machine.advance,ins,got,calleeName,localBody,Machine.frame,pure,Except.pure,bind,Except.bind,input,parked,form.proc]
    · have call : C.Views.Program.resolve unit.definitions site.symbol = some g.definition.func := by rw [←b.named,g.definition.selected]
      simp [C.Views.Program.enter,accept,call,b.placed,given,pick,C.Views.initial,target,saved]

structure Returning (p : Checked) (root : String) (notes : Core.Typing.Notes) (policy : RunPolicy) (scope : Addresses)
    (m : Memory) (f : Member p texts) (start : Slots) (pc : Nat) (s : Slots) (c : C.Views.Slots) : Prop where
  typed : Typed.Active p root notes policy f.proc start pc s
  history : StagedPath p policy f.proc start pc s
  published : Projection.Published f.worker m s c
  normalized : C.Views.Normalized f.worker.vars c
  remote : ∀ i k v, i < f.worker.params.length → c[i]! ≠ some (.loan (some k) v)
  permits : Within (footprint f.worker.vars c) scope

theorem Current.returning (st : Current im notes policy scope m f start pc s c loc mode) :
    Returning p root notes policy scope m f start pc s c :=
  ⟨st.typed,st.history,st.published,st.normalized,fun i _ _ => Loans.noLocal st.pins i,st.permits⟩

include typed in
private theorem resume (b : Bridge f g site xs ws y n) (ins : Invocation b pc)
    (fetch : f.worker.fetch loc = some (.call site))
    (before : Current im notes policy scope m f start pc s c loc)
    (opened : prepareCall s xs ws = .ok (some (Transfers.enter s b.plan,parents)))
    (earlier : Stack im notes policy scope m f start ks ls)
    (form : Interface g h) (cur : Returning p root notes policy scope m h (input b s) ret out dest)
    (point : h.proc.code[ret]? = some (.ret ok)) (edits : Confined scope initial m) :
    ∃ src, Machine.advance p policy ⟨h.proc,ret,out⟩ (parked b pc s parents :: ks) m = .ok src ∧
      Related im notes policy scope initial src (C.Views.Program.leave ok dest m.regions (saved b c :: ls)) := by
  have full := before.typed.call typed (dispatch im typed) (concrete im typed) ins opened (source g) (localBody g)
    (by unfold Typed.Literals; intros; trivial)
  have typed_ := cur.typed
  have path := cur.history
  have storage := cur.published.prefix_
  have child : C.Views.Normalized g.worker.params dest := by rw [←form.params]; exact C.Views.Normalized.prefix_ cur.normalized
  have permits := cur.permits
  rw [form.proc] at typed_ path point ⊢
  rw [form.params] at storage
  rw [form.vars] at permits
  have act := full.2 _ (.refl _) ok out ⟨ret,typed_,point⟩
  have hist := before.history.call ins opened (source g) path point
  obtain ⟨st,use_⟩ := regainWith b opened (retains b path) before.storage storage before.permits permits
  have count : b.routes.length = h.worker.params.length := by rw [form.params,←size b,b.binds.1]
  have edge : site.toInvocation.exit ok ∈ (C.Views.Block.call site).targets := by
    cases ok <;> simp [C.Views.Block.targets,C.Scalar.Invocation.exit]
  have pinned := Loans.restore_of before.pins (fun i k v hi => cur.remote i k v (count ▸ hi)) b.placed fetch edge
  let parent : Current im notes policy scope m f start (if ok then y else n) (restored s xs parents out)
      (C.Views.Call.restore c dest b.routes) (site.toInvocation.exit ok) :=
    ⟨before.member,before.gates,before.received,by cases ok <;> first | exact b.no | exact b.yes,before.trace.advance act hist (.call ins _ _),pinned,C.Views.Normalized.restore before.normalized b.placed child,st,use_,before.calledOrdinal fetch edge b.placed (.call ins _ _),before.resume fetch edge b.placed⟩
  simp only [C.Views.Program.leave,saved]
  refine ⟨_,?_,.next parent earlier edits⟩
  simp [Machine.advance,point,parked,restored,pure,Except.pure]

include typed in
theorem exiting (cur : Returning p root notes policy scope m f start pc s c)
    (stack : Stack im notes policy scope m f start ks ls) (point : f.proc.code[pc]? = some (.ret ok))
    (edits : Confined scope initial m) :
    ∃ src, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      Related im notes policy scope initial src (C.Views.Program.leave ok c m.regions ls) := by
  cases stack with
  | root form =>
    have typed_ := cur.typed.outputs typed point
    obtain ⟨size,fields⟩ := cur.published
    rw [form.proc] at typed_
    rw [form.vars] at size
    rw [form.params] at fields
    refine ⟨_,?_,.done typed_ ⟨size,fields⟩ edits⟩
    simp [Machine.advance,point,pure,Except.pure]
  | push b at_ fetch before opened older form => exact resume typed b at_ fetch before opened older form cur point edits

include typed in
theorem returning (cur : Current im notes policy scope m f start pc s c loc mode)
    (stack : Stack im notes policy scope m f start ks ls) (point : f.proc.code[pc]? = some (.ret ok))
    (edits : Confined scope initial m) :
    ∃ src, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok src ∧
      Related im notes policy scope initial src (C.Views.Program.leave ok c m.regions ls) :=
  exiting typed cur.returning stack point edits

end ViveProofs.Renderer.Views.Group
