-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Frame
import ViveProofs.Renderer.Low.Storage
import ViveProofs.Renderer.Plain.Block

/-! Each width specialization has the full demanded C effect
    when started in a corresponding physical frame. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Reference Native Reference.Machine
open Vive.C.Scalar
open Width (rep kept Bounds)
open WordDemand (project)
open Renderer.Statement (plain)

variable {e : Emitter} {pc dst yes no : Nat} {x y : Arg} {a b : UInt64} {slots : Slots}
variable {addr : Address} {store : Store} {f : Bin} {stmt : Vive.C.Statement}

private theorem projected (h : Bounds e pc slots) (mask : WordDemand.Mask) : Bounds e pc (project mask slots) := by
  constructor
  · intro i selected a read
    obtain ⟨v,orig,rfl⟩ := Low.original read
    exact Nat.lt_of_le_of_lt (Low.smaller mask _ _) (h.literals i selected v orig)
  · intro arg limit v known read
    obtain ⟨u,orig,rfl⟩ := Low.original read
    exact Nat.le_trans (Low.smaller mask _ _) (h.atSlot known orig)

theorem agrees (chosen_ : Chosen e.toProcedure) (applies : Width.Form.applies v e pc dst f x y)
    (supplied : (v.homes e).operands x y dst = some args)
    (visit : Vive.Analysis.Visit (RawStep e.proc policy) start pc slots) (bounds_ : Bounds e pc slots)
    (site : e.proc.code[pc]? = some (.step (.bin f dst x y) yes no))
    (types : Typing.HasOperands (Typing.env graph e.proc.decl plan) (.bin f dst x y))
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b)
    (live : Frame e addr store slots) (locals : List CType) :
    Width.Agrees (e.lowWords.contains dst) ((State.enter locals store).lookup addr)
      (v.term f args.left args.right) (f.eval a b) := by
  obtain ⟨mask,link⟩ := chosen_
  obtain ⟨lx,ry⟩ := input_types types
  obtain ⟨argX,argY,_⟩ := Renderer.operands supplied
  have result := Width.Form.eval applies (projected bounds_ mask)
    (WordDemand.project_read mask left) (WordDemand.project_read mask right)
    (live.input link v lx argX left locals) (live.input link v ry argY right locals)
  have cap := congrArg UInt64.toNat (link.1.binary site visit left right)
  rw [bits link,bits link] at cap
  obtain ⟨t,n,eval,kept_⟩ := result
  exact ⟨t,n,eval,kept_.trans (congrArg Int.ofNat cap)⟩

/-- C operand values follow from their declaration and the selected
    private storage, even when an intervening write produced high bits. -/
theorem step (cert : Width.Issued graph e pc dst f x y yes v args stmt)
    (demand : Chosen e.toProcedure) (reach : Reachable graph policy root argv mem e.proc pc slots)
    (root_ : root ∈ graph.procs) (arity : argv.size = root.decl.args.length)
    (site : e.proc.code[pc]? = some (.step (.bin f dst x y) yes no))
    (types : Typing.HasOperands (Typing.env graph e.proc.decl plan) (.bin f dst x y))
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b)
    (live : Frame e addr store slots) (dest : Writable store addr args.dst (rep (e.lowWords.contains dst))) :
    let u := f.eval a b
    let low := e.lowWords.contains dst
    let result := written store addr args.dst (rep low) (kept low u)
    let next := slots.set! dst (some (.word u))
    advance graph policy ⟨e.proc,pc,slots⟩ stack m = .ok (.next ⟨e.proc,yes,next⟩ stack m) ∧
    (∀ uses, execText (plain uses stmt) addr store = some ⟨Vive.C.label yes,result⟩) ∧
    (Separate e addr slots dst args.dst → Frame e addr result next) := by
  obtain ⟨_,trace⟩ := reach.history
  have caps_ := Width.bounds cert.scope reach root_ arity
  have loc := (Renderer.operands cert.operands).2.2
  rw [Width.Form.place] at loc
  refine ⟨?_,fun uses => ?_,fun apart => live.write loc apart _⟩
  · simp [advance,site,runOp,left,right,bind,Except.bind,pure,Except.pure]
  obtain ⟨t,n,parsed,eq⟩ := agrees demand cert.applies cert.operands trace.toRaw caps_ site types left right live []
  obtain ⟨old,writable⟩ := dest
  rw [execText,(cert.captured uses).parse]
  exact Plain.action ⟨⟨t,n⟩,parsed,eq⟩ writable

end ViveProofs.Renderer.Words.Demand
