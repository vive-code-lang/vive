-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Selection
import ViveProofs.Renderer.Views.Group.Division
import ViveProofs.Renderer.Views.Group.Tables
import ViveProofs.Renderer.Views.Group.Targets
import ViveProofs.Renderer.Views.Group.Calls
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

private theorem advanced {get : C.Views.Program.Resolver} {w : Worker} {block : Block} (fetch : w.fetch l = some block)
    (eval : C.Views.Block.eval w.vars slots heap block = some (.running next)) :
    C.Views.Program.ordinary get w ⟨l,slots,heap⟩ ks = .go w next ks := by
  cases block
  case call => cases eval
  case calculation => cases eval
  case product => cases eval
  case counted => cases eval
  case bounded => cases eval
  case capacity => cases eval
  case tiled => cases eval
  all_goals simp [C.Views.Program.ordinary,fetch,C.Views.step,eval]

private theorem jump {k : Nat} (rule : Rule root all f pc loc (.jump k) b) : b = .jump (C.label k) := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar _ h => cases h

private theorem returnAt {flag : Bool} (rule : Rule root all f pc loc (.ret flag) b) : b = .ret flag := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar _ h => cases h

private theorem noFault (rule : Rule root all f pc loc .fault b) : False := by
  cases rule with
  | plain h => cases b <;> contradiction
  | scalar _ h => cases h

variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

abbrev Advances (_cur : Current im notes policy scope m f start pc s c loc)
    (_stack : Stack im notes policy scope m f start ks ls)
    (_edits : Confined scope initial m) (src : Result Machine.Next := Machine.advance p policy ⟨f.proc,pc,s⟩ ks m)
    (actual := C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,c,m.regions⟩ ls) :=
  ∃ next, src = .ok next ∧ Related im notes policy scope initial next actual

private abbrev Ordinary (cur : Current im notes policy scope m f start pc s c loc)
    (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (src : Result Machine.Next := Machine.advance p policy ⟨f.proc,pc,s⟩ ks m) :=
  Advances cur stack edits src (C.Views.Program.ordinary (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,c,m.regions⟩ ls)

private theorem continuing {e : Effect} (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (act : Typed.Active p root notes policy f.proc start (if e.ok then y else n) e.slots)
    (history : StagedPath p policy f.proc start (if e.ok then y else n) e.slots)
    (go : src = .ok (Machine.Next.next ⟨f.proc,if e.ok then y else n,e.slots⟩ ks e.mem))
    (follow : Follows b f.worker.vars m c y n e (some ⟨f.worker.params.length,f.worker.vars⟩)) : Ordinary cur stack edits src := by
  obtain ⟨out,run_,st,change_⟩ := follow
  rw [←same] at run_
  obtain ⟨physical,eval,mark⟩ := Targets.running run_
  have modified := change_.bytes.weaken cur.permits
  obtain ⟨edge,upd⟩ := C.Views.Block.successor eval
  have pinned := Loans.changed fetch edge cur.pins (Member.anchors fetch) upd
  have current : Current im notes policy scope e.mem f start (if e.ok then y else n) e.slots out physical :=
    ⟨cur.member,continueAt cur.gates fetch eval,cur.received,nextLabel fetch eval mark,act,history,pinned,C.Views.Normalized.statement cur.normalized eval,st,fun r j h => cur.permits r j (change_.permits _ _ h)⟩
  refine ⟨_,go,?_⟩
  rw [advanced fetch eval]
  exact .next current (stack.after modified) (edits.trans modified)

include typed in
private theorem transfer (ins : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (good : atom op) (known : ∀ out, runOp policy s m op = .ok out → Follows b f.worker.vars m c y n out (some ⟨f.worker.params.length,f.worker.vars⟩)) :
    Ordinary cur stack edits := by
  obtain ⟨e,raw,act⟩ := activeStep (m := m) good typed (dispatch im) cur.typed ins
  exact continuing cur stack edits fetch same act (cur.history.op ins raw) (Library.advance_step ins raw) (known e raw)

include typed in
private theorem regular (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (rule : Rule root im.all f pc loc ins b) : Ordinary cur stack edits := by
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
    have next : Current im notes policy scope m f start k s c l :=
      ⟨cur.member,continueAt cur.gates fetch ran,cur.received,live,cur.typed.jump typed (dispatch im) site,.jump cur.history site,
        Loans.stay fetch (Block.successor ran).1 cur.pins,cur.normalized,cur.storage,cur.permits⟩
    refine ⟨.next ⟨f.proc,k,s⟩ ks m,by simp [Machine.advance,site,pure,Except.pure],?_⟩
    rw [advanced fetch ran]
    exact .next next stack edits
  | step op y n =>
    cases rule with
    | plain h => exact transfer typed cur stack edits site fetch same (atomic h) (fun _ => follows cur.storage h)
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
    | access plan h => exact transfer typed cur stack edits site fetch same (byteAtom h.1) (fun _ => guarded cur stack plan h)
    | field plan h =>
      obtain ⟨_,_,field,room,size⟩ := h
      exact transfer typed cur stack edits site fetch same (packedAtom field) fun _ ran =>
        (Packed.transfer cur.storage field (fun off => positioned cur stack plan (room off))
          (fun off => narrow cur plan (size off)) ran).follows
    | scalar ctx h =>
      obtain ⟨_,entered⟩ := arrival (grant := Compiler.Optimization.Assumptions.unrestricted.grant p) stack anyResponse
      exact transfer typed cur stack edits site fetch same (scalarAtom h)
        (fun _ => scalarWith (ctx.valid im.found entered) typed cur.typed site cur.storage cur.normalized h cur.history)
    | @call site_ _ _ _ _ child known path =>
      have call : rawBlock = .call site_ := by cases rawBlock <;> first | contradiction | exact same
      rw [call] at fetch
      obtain ⟨src,tgt,ran,actual,post⟩ := invoking typed path site fetch known cur stack edits
      refine ⟨src,ran,?_⟩
      simpa [C.Views.Program.ordinary,fetch,actual] using post

abbrev AdvancesWith (_cur : Current im notes policy scope m f start pc s c loc)
    (_stack : Stack im notes policy scope m f start ks ls) (_edits : Confined scope initial m) :=
  Advances _cur _stack _edits (ViveProofs.Optimization.BitDemand.advance cfg.read p policy ⟨f.proc,pc,s⟩ ks m)

private abbrev OrdinaryWith (cur : Current im notes policy scope m f start pc s c loc)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) :=
  Ordinary cur stack edits (ViveProofs.Optimization.BitDemand.advance cfg.read p policy ⟨f.proc,pc,s⟩ ks m)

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
  refine continuing cur stack edits (e := ViveProofs.Optimization.BitDemand.publish pick op e) fetch same act history ?_ use_.follows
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

private theorem direct {get : C.Views.Program.Resolver} {w : Worker} (run_ : w.fetch l = some b) (h : plain b) :
    C.Views.Program.advance get w ⟨l,c,heap⟩ ls = C.Views.Program.ordinary get w ⟨l,c,heap⟩ ls := by
  rw [C.Views.Program.advance,run_]
  cases b <;> first | rfl | contradiction

include typed in
theorem ordinaryStep (site : f.proc.code[pc]? = some ins) (land : Landing cfg im.all f pc ins loc) :
    AdvancesWith cur stack edits := by
  cases land with
  | direct run_ =>
    have match_ := mappedStep typed cur stack edits site run_
    obtain ⟨b,h,fetch,_⟩ := run_
    unfold AdvancesWith
    rw [direct fetch h]
    exact match_
  | choose t fetch ready yes no y n =>
    obtain ⟨l,taken,premises,physical⟩ := selectBranch (get:=C.Views.Program.resolve unit.definitions) (ls:=ls)
      typed cur stack site fetch ready
    have edge : l ∈ [t.yes,t.no] := by simpa using taken
    have edge := ready.includes edge
    obtain ⟨here,proof⟩ : C.Views.Control.Attached f.worker l pc ∧ At cfg im.all f pc ins l := by
      rcases taken with rfl | rfl
      · exact ⟨yes,y⟩
      · exact ⟨no,n⟩
    let next : Current im notes policy scope m f start pc s c l :=
      {cur with live := here, gates := carryExtent cur.gates fetch edge premises, pins := Loans.stay fetch edge cur.pins}
    obtain ⟨out,run_,rel⟩ := mappedStep typed next stack edits site proof
    exact ⟨out,run_,rel.follow physical⟩

theorem selectedStep {im : Image p root sym unit cfg} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) : AdvancesWith cur stack edits := by
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  exact ordinaryStep typed cur stack edits site (im.site cur.member site cur.live)

theorem step {im : Image p root sym unit} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) : Advances cur stack edits := by
  simpa only [AdvancesWith,Fields.read,ViveProofs.Optimization.BitDemand.advance_whole] using selectedStep typed cur stack edits

end ViveProofs.Renderer.Views.Group
