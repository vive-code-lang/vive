-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Payloads
import ViveProofs.Renderer.Views.Group.Selection
import ViveProofs.Renderer.Views.Group.Motion
import ViveProofs.Renderer.Views.Hoisted.Opening
import ViveProofs.Renderer.Views.Hoisted.Transition
import ViveProofs.Renderer.Views.Group.Division
import ViveProofs.Renderer.Views.Group.Numeric
import ViveProofs.Renderer.Views.Numeric.Transfer
import ViveProofs.Renderer.Views.Integer
import ViveProofs.Renderer.Views.Group.Targets
import ViveProofs.Renderer.Views.Group.Primitive
import ViveProofs.Renderer.Views.Group.Access
import ViveProofs.Renderer.Views.Iteration.Opening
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
  | localStep _ h => exact localStep typed cur stack edits site fetch same h
  | flagged _ rule => exact Renderer.Views.Hoisted.advance typed cur stack edits site fetch same rule
  | compound form test => exact Payloads.execute typed cur stack edits site fetch same form test
  | omitted form test => exact Payloads.omitted typed cur stack edits site fetch same form test
  | numericCopy h =>
    exact transfer typed cur stack edits site fetch same rfl (fun _ => Numeric.transferred (take:=false) typed cur.typed site cur.storage h)
  | numericMove h =>
    exact transfer typed cur stack edits site fetch same rfl (fun _ => Numeric.transferred (take:=true) typed cur.typed site cur.storage h)
  | integer form =>
    cases form with
    | bits fn arg dst => exact transfer typed cur stack edits site fetch same rfl (fun _ => Integer.direct cur.storage fn arg dst)
    | @interval _ g fn src range dst arg test_ value_ yes no =>
      have eq : rawBlock = .calculation (.guarded g) := by cases rawBlock <;> first | contradiction | exact same
      rw [eq] at fetch
      obtain ⟨next,go,rel⟩ := guardedStore typed cur stack edits site fetch dst yes no rfl
        (fun _ => Integer.guarded cur.storage fn src range arg dst test_ value_)
      exact ⟨next,go,by simpa [C.Views.Program.ordinary,fetch] using rel⟩
  | numeric h => exact numerical typed cur stack edits site fetch h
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
private theorem mappedStep (site : f.proc.code[pc]? = some ins) (at_ : At cfg im.all f pc ins loc) :
    OrdinaryWith cur stack edits := by
  obtain ⟨block,_,fetch,rule⟩ := at_
  exact mapped typed cur stack edits site fetch rfl rule (regular typed cur stack edits site fetch rfl)

include typed in
private theorem checkedDispatch {mode : Option (ViewC.Projection.Body cfg f)} {rule : String → Instr → Block → Prop}
    (cur : Current im notes policy scope m f start pc s c loc mode)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m)
    (site : f.proc.code[pc]? = some ins)
    (path : DispatchAt root f pc ins loc fun l => cfg.atLabel mode.isSome f pc l (rule l) ins)
    (step_ : ∀ {l z} (next : Current im notes policy scope m f start pc s z l mode),
      cfg.atLabel mode.isSome f pc l (rule l) ins → OrdinaryWith next stack edits) :
    AdvancesWith cur stack edits := by
  cases path with
  | direct run_ =>
    have match_ := step_ cur run_
    obtain ⟨b,h,fetch,_⟩ := run_
    unfold AdvancesWith
    rw [direct fetch h]
    exact match_
  | prepared fetch size live proof =>
    obtain ⟨out,ran,next⟩ := stage cur fetch size live
    unfold AdvancesWith
    simp only [C.Views.Program.advance,fetch,C.Views.Program.openBatch,ran]
    exact step_ next proof
  | marked fetch ready here proof =>
    obtain ⟨out,ok,next⟩ := Renderer.Views.Hoisted.set typed cur ready fetch here
    unfold AdvancesWith
    simp only [C.Views.Program.advance,fetch,C.Views.Program.mark,ok]
    exact step_ next proof
  | opening fetch ready yes no y n =>
    obtain ⟨l,out,ok,side,next⟩ := Renderer.Views.Iteration.open_ typed cur ready fetch yes no
    have proof : cfg.atLabel mode.isSome f pc l (rule l) ins := by rcases side with rfl | rfl <;> assumption
    have done := step_ next proof
    simpa [AdvancesWith,C.Views.Program.advance,fetch,C.Views.Program.opening,ok] using done
  | choose t fetch ready yes no y n =>
    obtain ⟨l,taken,premises,physical⟩ := selectBranch (ls:=ls)
      typed cur stack site fetch ready
    have edge : l ∈ [t.yes,t.no] := by simpa using taken
    have edge := ready.includes edge
    obtain ⟨here,proof⟩ : C.Views.Control.Attached f.worker l pc ∧ cfg.atLabel mode.isSome f pc l (rule l) ins := by
      rcases taken with rfl | rfl
      · exact ⟨yes,y⟩
      · exact ⟨no,n⟩
    have next := cur.selected fetch ready edge here premises
    obtain ⟨out,run_,rel⟩ := step_ next proof
    exact ⟨out,run_,rel.adjust physical⟩

include typed in
theorem projectedStep {body : ViewC.Projection.Body cfg f}
    (cur : Current im notes policy scope m f start pc s c loc (some body))
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m)
    (site : f.proc.code[pc]? = some ins) : AdvancesWith cur stack edits := by
  refine checkedDispatch (rule := ViewC.Projection.Step true f body.plan pc) typed cur stack edits site
    (body.atLabel site cur.live) ?_
  intro l z next h
  obtain ⟨b,_,fetch,rule⟩ := h
  exact mapped typed next stack edits site fetch rfl rule (localStep typed next stack edits site fetch rfl)

include typed in
private theorem fullStep (site : f.proc.code[pc]? = some ins) (land : Landing cfg im.all f pc ins loc) :
    AdvancesWith cur stack edits := by
  cases land with
  | projected body => exact projectedStep typed (cur.project body) stack edits site
  | dispatch path =>
    refine checkedDispatch (rule := Rule root im.all f pc) typed cur stack edits site path ?_
    exact fun next h => mappedStep typed next stack edits site h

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
