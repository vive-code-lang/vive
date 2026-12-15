-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Transition
import ViveProofs.Renderer.Views.Group.Division
import ViveProofs.Renderer.Views.Group.Conditional
import ViveProofs.Renderer.Views.Group.Prefix
import ViveProofs.Renderer.Views.Group.Fields
import ViveProofs.Optimization.BitDemand.Realization
import ViveProofs.Renderer.Views.Iteration.Opening
import ViveProofs.Renderer.Views.Iteration.Transition
import ViveProofs.Renderer.Views.Iteration.Reload
import ViveProofs.Renderer.Views.Projection.Scalar
import ViveProofs.Renderer.Views.Projection.Access

/-! Primitive steps in an exact or demand-checked projected frame.
    Each projected instruction takes the original edge and makes
    the original memory edits under the actual C assignment width. -/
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

variable {plan : AccessPlan p root f.proc}

private theorem translate (mode : Option (ViewC.Projection.Body cfg f)) (site : f.proc.code[pc]? = some (.step op y n))
    (seen : StagedPath p policy f.proc start pc s) (ran : runOp policy s m op = .ok effect) :
    ∃ alt, runOp policy (representedBy mode s) m op = .ok alt ∧ display mode alt = display mode effect := by
  cases mode with
  | none => exact ⟨effect,ran,rfl⟩
  | some b => exact Projection.substitute (b.width site) seen.toRaw ran

private theorem convertedStep (mode : Option (ViewC.Projection.Body cfg f)) (norm : C.Views.Normalized f.worker.vars c)
    (raw : Follows b f.worker.vars m c y n e locs) : Follows b f.worker.vars m c y n (display mode e) locs := by
  cases mode with
  | none => exact raw
  | some _ => exact Projection.finish raw norm

private theorem position (mode : Option (ViewC.Projection.Body cfg f)) (fits : Positioned s op) :
    Positioned (representedBy mode s) op := by
  cases mode with
  | none => exact fits
  | some _ => exact Projection.positioned fits

private theorem boundedWord (mode : Option (ViewC.Projection.Body cfg f)) (fits : Narrow s op) :
    Narrow (representedBy mode s) op := by
  cases mode with
  | none => exact fits
  | some _ => exact Projection.bounded fits

private theorem retained (mode : Option (ViewC.Projection.Body cfg f)) (e : Effect) :
    display mode e = Packed.retained mode.isSome f.worker.vars e := by cases mode <;> rfl

private theorem frame_twice (mode : Option (ViewC.Projection.Body cfg f)) :
    mode.isSome = true → Projection.represented f.worker.vars (representedBy mode s) = representedBy mode s := by
  cases mode <;> simp [representedBy,Projection.represented,WordDemand.project_twice]

include typed cur stack in
theorem followPrimitive (site : f.proc.code[pc]? = some (.step op y n))
    (rule : Primitive mode.isSome f plan pc loc (.step op y n) b) (ran : runOp policy s m op = .ok effect) :
    Follows b f.worker.vars m c y n (display mode effect) (some ⟨f.worker.params.length,f.worker.vars⟩) := by
  obtain ⟨alt,pref,eq⟩ := translate mode site cur.history ran
  cases rule with
  | plain h =>
    rw [←eq]
    exact convertedStep mode cur.normalized (follows cur.storage h pref)
  | access h =>
    rw [←eq]
    exact convertedStep mode cur.normalized <| testedByte cur.storage h.1 h.2.1 h.2.2.1
      (fun off => position mode (positioned cur stack plan (h.2.2.2.1 off)))
      (fun off => boundedWord mode (narrow cur plan (h.2.2.2.2 off))) pref
  | field h =>
    rw [←eq]
    obtain ⟨_,_,field,room,size⟩ := h
    rw [retained]
    exact (Packed.transfer cur.storage field
      (fun off => position mode (positioned cur stack plan (room off)))
      (fun off => boundedWord mode (narrow cur plan (size off))) pref (frame_twice mode)).follows
  | scalar h =>
    obtain ⟨_,entered⟩ := arrival (grant := Compiler.Optimization.Assumptions.unrestricted.grant p) stack anyResponse
    have check : Accurate plan.words.rows p policy f.proc start := plan.words.valid im.found entered
    cases mode with
    | none => exact scalarWith check typed cur.typed site cur.storage cur.normalized h cur.history ran
    | some _ => exact Projection.scalar check typed cur.typed site cur.storage cur.normalized h cur.history ran pref eq

variable {projected : Bool}

private theorem jump {k : Nat} (rule : Primitive projected f plan pc loc (.jump k) b) : b = .jump (C.label k) := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar h => cases h

private theorem returnAt {flag : Bool} (rule : Primitive projected f plan pc loc (.ret flag) b) : b = .ret flag := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar h => cases h

private theorem noFault (rule : Primitive projected f plan pc loc .fault b) : False := by
  cases rule with
  | plain h => cases b <;> contradiction
  | scalar h => cases h

include typed in
theorem primitiveStep (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (rule : Primitive mode.isSome f plan pc loc ins b) : Ordinary cur stack edits := by
  cases ins with
  | fault => exact (noFault rule).elim
  | ret flag =>
    obtain ⟨next,go,match_⟩ := returning typed cur stack site edits
    have returned : rawBlock = .ret flag := by
      rw [returnAt rule] at same
      cases rawBlock <;> first | contradiction | exact same
    rw [returned] at fetch
    exact ⟨next,go,by simpa [C.Views.Program.ordinary,C.Views.step,fetch,Block.eval] using match_⟩
  | jump k =>
    have src : (target rawBlock).eval f.worker.vars c m.regions = some (.running ⟨C.label k,c,m.regions⟩) := by rw [same,jump rule]; rfl
    obtain ⟨l,ran,mark⟩ := Targets.running src
    have live := nextLabel fetch ran mark
    have next : Current im notes policy scope m f start k s c l mode :=
      ⟨cur.member,continueAt cur.gates fetch ran,cur.received,live,cur.typed.jump typed (dispatch im) site,.jump cur.history site,
        Loans.stay fetch (Block.successor ran).1 cur.pins,cur.normalized,cur.storage,cur.permits,
        cur.stepOrdinal fetch ran (.jump site),cur.written fetch ran⟩
    refine ⟨.next ⟨f.proc,k,s⟩ ks m,by simp [Machine.advance,site,pure,Except.pure],?_⟩
    rw [advanced fetch ran]
    exact .next next stack edits
  | step op y n =>
    exact transfer typed cur stack edits site fetch same (primitiveAtom rule) (fun _ => followPrimitive typed cur stack site rule)

include typed in
theorem localStep (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some b)
    (same : target b = normalized) (h : ViewC.Projection.Step mode.isSome f plan pc loc ins normalized) :
    Ordinary cur stack edits := by
  cases h with
  | iteration proof => exact Renderer.Views.Iteration.advance typed cur stack edits site fetch same proof
  | cached alias ok =>
    exact transfer typed cur stack edits site fetch same (primitiveAtom ok) fun _ ran => by
      obtain ⟨out,step_,st,change_⟩ := followPrimitive typed cur stack site ok ran
      exact ⟨out,(Renderer.Views.Iteration.alias typed cur alias).trans step_,st,change_⟩
  | primitive proof => exact primitiveStep typed cur stack edits site fetch same proof
  | @division _ _ _ _ _ _ t spec =>
    have raw : b = .calculation (.division t) := by cases b <;> first | contradiction | exact same
    rw [raw] at fetch
    obtain ⟨next,go,relation⟩ := division typed cur stack edits site fetch spec
    exact ⟨next,go,by simpa [C.Views.Program.ordinary,fetch] using relation⟩

open ViveProofs.Optimization.BitDemand (adjust publish)

private theorem keep_adjust (m : WordDemand.Mask) (d : Nat) (x : UInt64) (f : BitDemand.Footprint) :
    WordDemand.stored m d (Optimization.BitDemand.project f (WordDemand.stored m d x)) =
      WordDemand.stored m d (Optimization.BitDemand.project f x) := by
  unfold WordDemand.stored
  split
  · simp only [Optimization.BitDemand.project,UInt64.toUInt32_and,UInt32.toUInt32_toUInt64]
  · rfl

private theorem adjust_projected (m : WordDemand.Mask) (s : Slots) (d : Nat) (f : BitDemand.Footprint) :
    WordDemand.project m (adjust (WordDemand.project m s) d f) = WordDemand.project m (adjust s d f) := by
  have cell : (WordDemand.project m s)[d]? = Option.map (WordDemand.projectCell m d) s[d]? := by
    simp [WordDemand.project]
  unfold adjust
  rw [cell]
  cases s[d]? with
  | none => exact WordDemand.project_twice m s
  | some v =>
    cases v with
    | none => exact WordDemand.project_twice m s
    | some v =>
      cases v <;> try exact WordDemand.project_twice m s
      simp only [Option.map,Option.join,Option.bind,id,WordDemand.project_set,WordDemand.project_twice,
        WordDemand.projectCell,keep_adjust]

/-- Projecting a local before selecting bytes leaves the projected payload unchanged. -/
private theorem projected_publish (mode : Option (ViewC.Projection.Body cfg f)) (pick : Optimization.BitDemand.Choice) (op : Op) (e : Effect) :
    display mode (publish pick op (display mode e)) = display mode (publish pick op e) := by
  cases mode with
  | none => rfl
  | some b =>
    by_cases ok : e.ok
    · cases hit : BitDemand.Flow.loadSite op with
      | none => simp only [display,representedBy,Projection.represented,publish,ok,↓reduceIte,hit,WordDemand.project_twice]
      | some v => cases v; simp only [display,representedBy,Projection.represented,publish,ok,↓reduceIte,hit,adjust_projected]
    · simp [display,representedBy,Projection.represented,publish,ok,WordDemand.project_twice]

include typed in
private theorem load (site : f.proc.code[pc]? = some (.step (.byteLoad dst src i l) y n))
    (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = .packed t) (plan : AccessPlan p root f.proc)
    (alias : ViewC.Iteration.Alias f pc loc (.packed t) (.packed original))
    (h : permittedRead cfg.read f plan pc loc dst src i l y n original mode.isSome) : OrdinaryWith cur stack edits := by
  let pick := cfg.read f.proc.decl.name pc
  let op := Op.byteLoad dst src i l
  have step_ (mem : Memory) := activeStep (m := mem) (op := op) rfl typed (dispatch im) cur.typed site
  obtain ⟨e,raw,_⟩ := step_ m
  obtain ⟨alt,explain⟩ := ViveProofs.Optimization.BitDemand.explain raw pick (by
    intro v read
    have get : readByteView (representedBy mode s) src = .ok v := by
      cases mode with
      | none => exact read
      | some _ => exact WordDemand.project_view _ read
    obtain ⟨_,_,enc,_⟩ := cur.storage.view get
    exact enc.external)
  obtain ⟨_,seen,act⟩ := step_ alt
  cases Except.ok.inj (explain.symm.trans seen)
  obtain ⟨mask,foot⟩ := demanded cfg (List.mem_of_find?_eq_some (source f)) site
  obtain ⟨_,check,bound⟩ := h
  obtain ⟨physical,run,eq⟩ := translate mode site cur.history raw
  have use_ := Packed.selectedLoad cur.storage check foot
    (fun omitted => position mode (positioned cur stack plan (bound omitted))) run (frame_twice mode)
  rw [←retained,←projected_publish mode pick op physical,eq,projected_publish] at use_
  have history := cur.history.op site explain
  have edge := RawStep.op site explain
  obtain ⟨out,ran,st,change_⟩ := use_.follows
  refine continuing cur stack edits (e := publish pick op e) fetch same act history edge ?_
    ⟨out,(Renderer.Views.Iteration.alias typed cur alias).trans ran,st,change_⟩
  dsimp only [op] at raw
  simp only [ViveProofs.Optimization.BitDemand.advance,site,ViveProofs.Optimization.BitDemand.calls,
    Bool.false_eq_true,↓reduceIte,ViveProofs.Optimization.BitDemand.operation,raw,op,Except.map]
  rfl

include typed in
theorem mapped (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    {rule : Instr → Block → Prop} (checked : Action cfg mode.isSome f pc loc rule ins b)
    (regular : rule ins b → Ordinary cur stack edits) : OrdinaryWith cur stack edits := by
  cases checked with
  | regular shape r =>
    unfold OrdinaryWith
    rw [ViveProofs.Optimization.BitDemand.intact (f := ⟨f.proc,pc,s⟩) site shape]
    exact regular r
  | selected plan alias proof => exact load typed cur stack edits site fetch same plan alias proof

variable {body : ViewC.Projection.Body cfg f}

include typed in
private theorem atProjected (cur : Current im notes policy scope m f start pc s c loc (some body))
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m)
    (site : f.proc.code[pc]? = some ins) (at_ : ViewC.Projection.At cfg f body.plan pc loc ins) : OrdinaryWith cur stack edits := by
  obtain ⟨b,_,fetch,h⟩ := at_
  exact mapped typed cur stack edits site fetch rfl h (localStep typed cur stack edits site fetch rfl)

include typed in
theorem projectedStep (cur : Current im notes policy scope m f start pc s c loc (some body))
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m)
    (site : f.proc.code[pc]? = some ins) : AdvancesWith cur stack edits := by
  unfold AdvancesWith
  cases body.atLabel site cur.live with
  | direct h =>
    have run_ := atProjected typed cur stack edits site h
    obtain ⟨_,simple,fetch,_⟩ := h
    rw [direct fetch simple]
    exact run_
  | opening fetch ready y n yes no =>
    obtain ⟨l,out,ok,side,next⟩ := Renderer.Views.Iteration.open_ typed cur ready fetch y n
    have at_ : ViewC.Projection.At cfg f body.plan pc l ins := by rcases side with rfl | rfl <;> assumption
    simp only [C.Views.Program.advance,fetch,C.Views.Program.opening,ok]
    exact atProjected typed next stack edits site at_
  | prefixScan fetch ready here at_ =>
    have e := Choice.prefixScan (root:=root) (ins:=ins) ready
    have next := cur.selected fetch e (e.includes (List.mem_cons_self ..)) here rfl
    obtain ⟨out,ran,related⟩ := atProjected typed next stack edits site at_
    refine ⟨out,ran,related.adjust ?_⟩
    simp only [C.Views.Program.advance,fetch]
    exact prefixScan typed cur stack ready true
  | choice fetch kind ready y n yes no =>
    obtain ⟨l,taken,offer_,match_⟩ := selectConditional (get:=C.Views.Program.resolve unit.definitions) (ls:=ls) typed cur site fetch ready kind
    have edge := ready.includes (List.mem_cons.mpr (taken.imp_right (List.mem_singleton.mpr ·)))
    obtain ⟨here,at_⟩ : C.Views.Control.Attached f.worker l pc ∧ ViewC.Projection.At cfg f body.plan pc l ins := by
      rcases taken with rfl | rfl
      · exact ⟨y,yes⟩
      · exact ⟨n,no⟩
    have next := cur.selected fetch ready edge here offer_
    rw [match_]
    exact atProjected typed next stack edits site at_

theorem Current.noProjection (cur : Current im notes policy scope m f start pc s c loc mode)
    (site : f.proc.code[pc]? = some (.step (.call name ts xs ws) y n)) : mode = none := by
  cases mode with
  | none => rfl
  | some body => have h := body.width site; cases h

end ViveProofs.Renderer.Views.Group
