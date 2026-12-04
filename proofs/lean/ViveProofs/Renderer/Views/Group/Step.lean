-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Selection
import ViveProofs.Renderer.Views.Group.Motion
import ViveProofs.Renderer.Views.Hoisted.Opening
import ViveProofs.Renderer.Views.Hoisted.Transition
import ViveProofs.Renderer.Views.Iteration.Opening
import ViveProofs.Renderer.Views.Iteration.Transition
import ViveProofs.Renderer.Views.Group.Division
import ViveProofs.Renderer.Views.Group.Numeric
import ViveProofs.Renderer.Views.Numeric.Transfer
import ViveProofs.Renderer.Views.Group.Tables
import ViveProofs.Renderer.Views.Group.Targets
import ViveProofs.Renderer.Views.Group.Primitive
import ViveProofs.Renderer.Views.Group.Access
import ViveProofs.Renderer.Views.Group.Fields
import ViveProofs.Optimization.BitDemand.Realization

/-! Match one instruction of the original machine with the labeled
    C block and its complete call stack. Direct edits preserve the
    bounds of every suspended descriptor. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Worker Block)
open C.Views.Control (target)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

include typed in
private theorem regular (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (rule : Rule root im.all f pc loc ins b) : Ordinary cur stack edits := by
  cases rule with
  | iteration found => exact Renderer.Views.Iteration.advance typed cur stack edits site fetch same found
  | flagged _ rule => exact Renderer.Views.Hoisted.advance typed cur stack edits site fetch same rule
  | cached alias _ ok => exact Renderer.Views.Iteration.replaced typed cur stack edits site fetch same alias ok
  | primitive _ h => exact primitiveStep typed cur stack edits site fetch same h
  | @reload op y n u proof =>
    have b : rawBlock = .calculation (.saved u) := by cases rawBlock <;> first | contradiction | exact same
    rw [b] at fetch
    exact cached typed cur stack edits site fetch proof
  | numericCopy h =>
    exact transfer typed cur stack edits site fetch same rfl (fun _ => Numeric.transferred (take:=false) typed cur.typed site cur.storage h)
  | numericMove h =>
    exact transfer typed cur stack edits site fetch same rfl (fun _ => Numeric.transferred (take:=true) typed cur.typed site cur.storage h)
  | numeric h => exact numerical typed cur stack edits site fetch h
  | @division _ _ _ _ _ _ t spec =>
    have b : rawBlock = .calculation (.division t) := by cases rawBlock <;> first | contradiction | exact same
    rw [b] at fetch
    obtain ⟨next,go,relation⟩ := division typed cur stack edits site fetch spec
    exact ⟨next,go,by simpa [C.Views.Program.ordinary,fetch] using relation⟩
  | @table _ _ _ _ g spec =>
    have b : rawBlock = .calculation (.guarded g) := by cases rawBlock <;> first | contradiction | exact same
    rw [b] at fetch
    obtain ⟨next,go,relation⟩ := subscripted typed cur stack edits site fetch spec
    exact ⟨next,go,by simpa [C.Views.Program.ordinary,fetch] using relation⟩
  | @product _ _ _ _ _ _ t _ src spec =>
    have b : rawBlock = .product t := by cases rawBlock <;> first | contradiction | exact same
    rw [b] at fetch
    obtain ⟨next,go,relation⟩ := multiplication typed cur stack edits site src fetch spec
    exact ⟨next,go,by simpa [C.Views.Program.ordinary,fetch] using relation⟩
  | loan h =>
    exact transfer typed cur stack edits site fetch same (Loans.atomic h) (fun _ => Loans.transfer typed cur.typed site cur.storage cur.pins h)
  | @call site_ _ _ _ _ child known path =>
    have call : rawBlock = .call site_ := by cases rawBlock <;> first | contradiction | exact same
    rw [call] at fetch
    obtain ⟨src,tgt,ran,actual,post⟩ := invoking typed path site fetch known cur stack edits
    refine ⟨src,ran,?_⟩
    simpa [C.Views.Program.ordinary,fetch,actual] using post

include typed in
private theorem load (site : f.proc.code[pc]? = some (.step (.byteLoad dst src i l) y n))
    (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = .packed t) (plan : AccessPlan p root f.proc)
    (h : permittedRead cfg.read f plan pc loc dst src i l y n t) : OrdinaryWith cur stack edits := by
  let pick := cfg.read f.proc.decl.name pc
  let op := Op.byteLoad dst src i l
  have step_ (mem : Memory) := activeStep (m := mem) (op := op) rfl typed (dispatch im) cur.typed site
  obtain ⟨e,raw,_⟩ := step_ m
  obtain ⟨alt,explain⟩ := ViveProofs.Optimization.BitDemand.explain raw pick
  obtain ⟨_,seen,act⟩ := step_ alt
  cases Except.ok.inj (explain.symm.trans seen)
  obtain ⟨mask,foot⟩ := demanded cfg (List.mem_of_find?_eq_some (source f)) site
  obtain ⟨_,check,bound⟩ := h
  have use_ := Packed.selectedLoad cur.storage check foot (fun omitted => positioned cur stack plan (bound omitted)) raw
  have history := cur.history.op site explain
  have edge := RawStep.op site explain
  refine continuing cur stack edits (e := ViveProofs.Optimization.BitDemand.publish pick op e) fetch same act history edge ?_ use_.follows
  dsimp only [op] at raw
  simp only [ViveProofs.Optimization.BitDemand.advance,site,ViveProofs.Optimization.BitDemand.calls,
    Bool.false_eq_true,↓reduceIte,ViveProofs.Optimization.BitDemand.operation,raw,op,Except.map]
  rfl

include typed in
private theorem mappedStep (site : f.proc.code[pc]? = some ins) (at_ : At cfg im.all f pc ins loc) :
    OrdinaryWith cur stack edits := by
  obtain ⟨block,_,fetch,rule⟩ := at_
  generalize same : target block = b at rule
  cases rule.action with
  | regular shape r =>
    unfold OrdinaryWith
    rw [ViveProofs.Optimization.BitDemand.intact (f := ⟨f.proc,pc,s⟩) site shape]
    exact regular typed cur stack edits site fetch same r
  | selected plan proof => exact load typed cur stack edits site fetch same plan proof

include typed in
private theorem fullStep (site : f.proc.code[pc]? = some ins) (land : Landing cfg im.all f pc ins loc) :
    AdvancesWith cur stack edits := by
  cases land with
  | projected body => exact projectedStep typed (cur.project body) stack edits site
  | prepared fetch size live proof =>
    obtain ⟨out,ran,next⟩ := stage cur fetch size live
    unfold AdvancesWith
    simp only [C.Views.Program.advance,fetch,C.Views.Program.openBatch,ran]
    exact mappedStep typed next stack edits site proof
  | direct run_ =>
    have match_ := mappedStep typed cur stack edits site run_
    obtain ⟨b,h,fetch,_⟩ := run_
    unfold AdvancesWith
    rw [direct fetch h]
    exact match_
  | marked fetch ready here proof =>
    obtain ⟨out,ok,next⟩ := Renderer.Views.Hoisted.set typed cur ready fetch here
    unfold AdvancesWith
    simp only [C.Views.Program.advance,fetch,C.Views.Program.mark,ok]
    exact mappedStep typed next stack edits site proof
  | opening fetch ready yes no y n =>
    obtain ⟨l,out,ok,side,next⟩ := Renderer.Views.Iteration.open_ typed cur ready fetch yes no
    have proof : At cfg im.all f pc ins l := by rcases side with rfl | rfl <;> assumption
    have done := mappedStep typed next stack edits site proof
    simpa [AdvancesWith,C.Views.Program.advance,fetch,C.Views.Program.opening,ok] using done
  | choose t fetch ready yes no y n =>
    obtain ⟨l,taken,premises,physical⟩ := selectBranch (ls:=ls)
      typed cur stack site fetch ready
    have edge : l ∈ [t.yes,t.no] := by simpa using taken
    have edge := ready.includes edge
    obtain ⟨here,proof⟩ : C.Views.Control.Attached f.worker l pc ∧ At cfg im.all f pc ins l := by
      rcases taken with rfl | rfl
      · exact ⟨yes,y⟩
      · exact ⟨no,n⟩
    let next : Current im notes policy scope m f start pc s c l :=
      {cur with
        live := here
        gates := carryExtent cur.gates fetch edge premises.extents
        pins := Loans.stay fetch edge cur.pins
        ordinals := premises.ordinals cur fetch edge (by cases ready <;> rfl),
        memos := cur.retain fetch edge (by cases ready <;> rfl)}
    obtain ⟨out,run_,rel⟩ := mappedStep typed next stack edits site proof
    exact ⟨out,run_,rel.adjust physical⟩

include typed in
theorem ordinaryStep (cur : Current im notes policy scope m f start pc s c loc mode)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m)
    (site : f.proc.code[pc]? = some ins) (land : Landing cfg im.all f pc ins loc) :
    AdvancesWith cur stack edits := by
  cases mode with
  | none => exact fullStep typed cur stack edits site land
  | some _ => exact projectedStep typed cur stack edits site

theorem selectedStep {im : Image p root sym unit cfg} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc mode) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) : AdvancesWith cur stack edits := by
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  exact ordinaryStep typed cur stack edits site (im.site cur.member site cur.live)

theorem step {im : Image p root sym unit} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc mode) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) : Advances cur stack edits := by
  simpa only [AdvancesWith,Fields.read,ViveProofs.Optimization.BitDemand.advance_whole] using selectedStep typed cur stack edits

end ViveProofs.Renderer.Views.Group
