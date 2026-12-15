-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Transition
import ViveProofs.Renderer.Views.Projection.Scalar
import ViveProofs.Renderer.Views.Motion.Retains

/-! Each private batch is a prelude to the source instruction at
    its actual continuation. A reload then executes the ordinary
    word operation represented by the saved equation. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Worker Block)
open C.Views.Control (target)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc mode)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

include cur in
theorem stage (fetch : f.worker.fetch loc = some (.calculation (.batch x)))
    (words : f.wordSuffix) (here : C.Views.Control.Attached f.worker x.target pc) :
    ∃ out, x.run f.worker.vars c = some out ∧ Current im notes policy scope m f start pc s out x.target mode := by
  have rule := Motion.site f.motion.accepted fetch
  obtain ⟨out,ran,record_,retain⟩ := Motion.execute_batch rule cur.memos cur.storage.physical
  have edge : x.target ∈ (Block.calculation (.batch x)).targets := .head _
  refine ⟨out,ran,⟨cur.member,carryExtent cur.gates fetch edge rfl,cur.received,here,cur.typed,cur.history,
    retain.pinned (Loans.stay fetch edge cur.pins),retain.normalized cur.normalized,retain.storage cur.storage (cur.required_bound words),
    (fun _ _ h => cur.permits _ _ (retain.footprint h)),cur.ordinals.batch cur.live fetch edge,record_⟩⟩

include typed in
theorem cached (site : f.proc.code[pc]? = some (.step op y n))
    (fetch : f.worker.fetch loc = some (.calculation (.saved x)))
    (spec : ViewC.Motion.Source mode.isSome f.proc pc f.motion.plan loc f.worker.vars (.step op y n) x) :
    Ordinary cur stack edits := by
  obtain ⟨eff,raw,act⟩ := activeStep (m:=m) (scalarAtom spec.effect) typed (dispatch im typed) cur.typed site
  let used := ViewC.Motion.Tracked f.motion.plan x
  obtain ⟨⟨out,eval,st,edit⟩,exact_⟩ :
      Follows (ViewC.Motion.assignment x spec.value) f.worker.vars m c y n (display mode eff)
        (some ⟨f.worker.params.length,f.worker.vars⟩) ∧ (used → FitsWrite f.worker.vars c (ViewC.Motion.assignment x spec.value)) := by
    cases mode with
    | none =>
      obtain ⟨ran,fit⟩ := scalarStores blank_accurate typed cur.typed site cur.storage cur.normalized spec.effect cur.history raw
      exact ⟨ran,fun _ => fit⟩
    | some body =>
      obtain ⟨alt,pref,eq⟩ := Projection.substitute (body.width site) cur.history.toRaw raw
      refine ⟨Projection.scalar blank_accurate typed cur.typed site cur.storage cur.normalized spec.effect cur.history raw pref eq,?_⟩
      intro required
      obtain ⟨i,at_⟩ := Option.isSome_iff_exists.mp ((spec.exactCopy rfl).resolve_right (fun no => no required))
      intro _ j _ found narrow
      rw [←Option.some.inj ((wide at_).1.symm.trans found),(wide at_).2] at narrow
      cases narrow
  obtain ⟨v,computed,more⟩ := Option.bind_eq_some.mp eval
  obtain ⟨target_,put,done⟩ := Option.bind_eq_some.mp more
  have got : C.Views.value (C.Views.lookup f.worker.vars c) spec.value = some v := computed
  have write : C.Views.putWord f.worker.vars c x.dst v = some target_ := put
  obtain ⟨next,equal,heap⟩ := C.Views.Frame.mk.inj (C.Views.Status.running.inj (Option.some.inj done))
  change target_ = out at equal
  subst target_
  have cached_ := (Motion.reload cur.memos spec.reload spec.ordinary).trans got
  have cycle : x.step f.worker.vars c = some (x.target,out) := by
    change C.Views.readWord c (C.Views.Motion.address f.worker.vars x.key) = _ at cached_
    simp [C.Views.Motion.Use.step,cached_,write]
  have edge : x.target ∈ (Block.calculation (.saved x)).targets := .head _
  have present_ : C.Views.Control.Attached f.worker x.target (if eff.ok then y else n) := by
    obtain ⟨as,bs,list,_⟩ := List.lookup_eq_some_iff.mp fetch
    have row : (loc,Block.calculation (.saved x)) ∈ f.worker.blocks := by rw [list]; simp
    exact ⟨next,f.linked.2 _ row _ edge⟩
  have pins : Loans.Pinned f.worker x.target out := by
    obtain ⟨i,number,rest⟩ := Option.bind_eq_some.mp write
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
    cases eq
    exact Loans.update fetch edge cur.pins (by simp [C.Views.Loans.touched,C.Views.Calculation.touched,number]) (by simp)
  have saved : Motion.Recorded f.motion.plan f.worker x.target out := by
    by_cases required : used
    · exact cur.memos.step f.motion.accepted fetch edge rfl
        (Motion.saved cached_ write (fun i => exact_ required v i got))
    have ok := (Motion.site f.motion.accepted fetch) x.target edge
    refine Motion.retained ok (Motion.stablePut (fun _ hit => by simp [C.Views.Loans.touched,C.Views.Calculation.touched,hit]) write) ?_ ?_ cur.memos
    · rintro _ h ⟨rfl,_⟩
      exact (required (.inl h)).elim
    · rintro _ h ⟨_,_,rfl⟩
      exact (required (.inr h)).elim
  have changed_ := edit.bytes.weaken cur.permits
  let here : Current im notes policy scope eff.mem f start (if eff.ok then y else n) eff.slots out x.target mode :=
    ⟨cur.member,carryExtent cur.gates fetch edge rfl,cur.received,present_,act,.op cur.history site raw,pins,
      C.Views.Normalized.put cur.normalized write,st,fun r i h => cur.permits r i (edit.permits r i h),
      cur.advanceOrdinal fetch edge rfl (.op site raw),saved⟩
  refine ⟨_,Library.advance_step site raw,?_⟩
  simp only [C.Views.Program.ordinary,fetch,C.Views.Program.calculate,C.Views.Calculation.step,cycle]
  rw [heap]
  exact .next here (stack.after changed_) (edits.trans changed_)

end ViveProofs.Renderer.Views.Group
