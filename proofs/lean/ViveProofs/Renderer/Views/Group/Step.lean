-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {cfg : Fields p root} {im : Image p root sym unit cfg}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

private theorem advanced {get : C.Views.Program.Resolver} {w : Worker} {block : Block} (fetch : w.fetch l = some block)
    (eval : C.Views.Block.eval w.vars slots heap block = some (.running next)) :
    C.Views.Program.advance get w ⟨l,slots,heap⟩ ks = .go w next ks := by
  cases block
  case call => cases eval
  all_goals simp [C.Views.Program.advance,fetch,C.Views.step,eval]

private theorem jump {k : Nat} (rule : Rule root all f pc (.jump k) b) : b = .jump (C.label k) := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar _ h => cases h

private theorem returnAt {flag : Bool} (rule : Rule root all f pc (.ret flag) b) : b = .ret flag := by
  cases rule with
  | plain h => cases b <;> first | contradiction | cases h; rfl
  | scalar _ h => cases h

private theorem noFault (rule : Rule root all f pc .fault b) : False := by
  cases rule with
  | plain h => cases b <;> contradiction
  | scalar _ h => cases h

variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

abbrev Advances (_cur : Current im notes policy scope m f start pc s c)
    (_stack : Stack im notes policy scope m f start ks ls)
    (_edits : Confined scope initial m) (src : Result Machine.Next := Machine.advance p policy ⟨f.proc,pc,s⟩ ks m) :=
  ∃ next, src = .ok next ∧ Related im notes policy scope initial next
    (C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨C.label pc,c,m.regions⟩ ls)

private theorem continuing {e : Effect} (fetch : f.worker.fetch (C.label pc) = some b)
    (act : Typed.Active p root notes policy f.proc start (if e.ok then y else n) e.slots)
    (history : Reference.History p policy f.proc start (if e.ok then y else n) e.slots)
    (go : src = .ok (Machine.Next.next ⟨f.proc,if e.ok then y else n,e.slots⟩ ks e.mem))
    (follow : Follows b f.worker.vars m c y n e) : Advances cur stack edits src := by
  obtain ⟨out,eval,st,change_⟩ := follow
  have modified := change_.bytes.weaken cur.permits
  obtain ⟨edge,upd⟩ := C.Views.Block.successor eval
  have pinned := Loans.changed fetch edge cur.pins (Member.anchors fetch) upd
  have current : Current im notes policy scope e.mem f start (if e.ok then y else n) e.slots out :=
    ⟨cur.member,cur.gates,nextLabel fetch eval,act,history,pinned,C.Views.Normalized.statement cur.normalized eval,st,fun r j h => cur.permits r j (change_.permits _ _ h)⟩
  refine ⟨_,go,?_⟩
  rw [advanced fetch eval]
  exact .next current (stack.after modified) (edits.trans modified)

include typed in
private theorem transfer (ins : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch (C.label pc) = some b)
    (good : atom op) (known : ∀ out, runOp policy s m op = .ok out → Follows b f.worker.vars m c y n out) :
    Advances cur stack edits := by
  obtain ⟨e,raw,act⟩ := activeStep (m := m) good typed (dispatch im) cur.typed ins
  exact continuing cur stack edits fetch act (cur.history.op ins raw) (Library.advance_step ins raw) (known e raw)

include typed in
private theorem regular (site : f.proc.code[pc]? = some ins) (fetch : f.worker.fetch (C.label pc) = some b)
    (rule : Rule root im.all f pc ins b) : Advances cur stack edits := by
  cases ins with
  | fault => exact (noFault rule).elim
  | ret flag =>
    obtain ⟨next,go,match_⟩ := returning typed cur stack site edits
    rw [returnAt rule] at fetch
    exact ⟨next,go,by simpa [C.Views.Program.advance,C.Views.step,fetch,Block.eval] using match_⟩
  | jump k =>
    rw [jump rule] at fetch
    have live : labeled f k := nextLabel (slots := c) (heap := m.regions) fetch rfl
    have next : Current im notes policy scope m f start k s c :=
      ⟨cur.member,cur.gates,live,cur.typed.jump typed (dispatch im) site,.jump cur.history site,Loans.stay fetch (.head _) cur.pins,cur.normalized,cur.storage,cur.permits⟩
    refine ⟨.next ⟨f.proc,k,s⟩ ks m,by simp [Machine.advance,site,pure,Except.pure],?_⟩
    simp [C.Views.Program.advance,C.Views.step,fetch,Block.eval]
    exact .next next stack edits
  | step op y n =>
    cases rule with
    | plain h => exact transfer typed cur stack edits site fetch (atomic h) (fun _ => follows cur.storage h)
    | loan h =>
      exact transfer typed cur stack edits site fetch (Loans.atomic h) (fun _ => Loans.transfer typed cur.typed site cur.storage cur.pins h)
    | access plan h => exact transfer typed cur stack edits site fetch (byteAtom h.1) (fun _ => guarded cur stack plan h)
    | field plan h =>
      obtain ⟨_,_,field,room,size⟩ := h
      exact transfer typed cur stack edits site fetch (packedAtom field) fun _ ran =>
        (Packed.transfer cur.storage field (fun off => positioned cur stack plan (room off))
          (fun off => narrow cur plan (size off)) ran).follows
    | scalar ctx h =>
      obtain ⟨_,entered⟩ := arrival (grant := Compiler.Optimization.Assumptions.unrestricted.grant p) stack
      exact transfer typed cur stack edits site fetch (scalarAtom h)
        (fun _ => scalarWith (ctx.valid im.found entered) typed cur.typed site cur.storage cur.normalized h cur.history)
    | call child known path =>
      obtain ⟨src,tgt,ran,actual,post⟩ := invoking typed path site fetch known cur stack edits
      refine ⟨src,ran,?_⟩
      simpa [C.Views.Program.advance,fetch,actual] using post

abbrev AdvancesWith (_cur : Current im notes policy scope m f start pc s c)
    (_stack : Stack im notes policy scope m f start ks ls) (_edits : Confined scope initial m) :=
  Advances _cur _stack _edits (ViveProofs.Optimization.BitDemand.advance cfg.read p policy ⟨f.proc,pc,s⟩ ks m)

include typed in
private theorem load (site : f.proc.code[pc]? = some (.step (.byteLoad dst src i l) y n))
    (fetch : f.worker.fetch (C.label pc) = some (.packed t)) (plan : AccessPlan p root f.proc)
    (h : permittedRead cfg.read f plan pc dst src i l y n t) : AdvancesWith cur stack edits := by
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
  refine continuing cur stack edits (e := ViveProofs.Optimization.BitDemand.publish pick op e) fetch act history ?_ use_.follows
  dsimp only [op] at raw
  simp only [ViveProofs.Optimization.BitDemand.advance,site,ViveProofs.Optimization.BitDemand.calls,
    Bool.false_eq_true,↓reduceIte,ViveProofs.Optimization.BitDemand.operation,raw,op,Except.map]
  rfl

include typed in
theorem selectedStep : AdvancesWith cur stack edits := by
  obtain ⟨_,_,ins,site,_,_,_⟩ := Typed.site typed cur.typed.position.reached
  obtain ⟨b,fetch,rule⟩ := im.site cur.member site cur.live
  cases rule.action with
  | regular shape r =>
    unfold AdvancesWith
    rw [ViveProofs.Optimization.BitDemand.intact (f := ⟨f.proc,pc,s⟩) site shape]
    exact regular typed cur stack edits site fetch r
  | selected plan proof => exact load typed cur stack edits site fetch plan proof

theorem step {im : Image p root sym unit} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) : Advances cur stack edits := by
  simpa only [AdvancesWith,Fields.read,ViveProofs.Optimization.BitDemand.advance_whole] using selectedStep typed cur stack edits

end ViveProofs.Renderer.Views.Group
