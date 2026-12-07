-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Width.Result

/-! A single issued word assignment in a prepared worker performs
    exactly the Reference step with the selected physical word width. -/
namespace ViveProofs.Renderer.Words.Width
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Statement (plain)
open IntegerSource (Captured)
open Readback (Prefix)
variable {graph : Checked} {e : Emitter} {pc dst yes no : Nat} {x y : Arg} {f : Bin}
variable {v : Form} {args : ScalarC.Operands} {stmt : Vive.C.Statement}

structure Issued (graph : Checked) (e : Emitter) (pc dst : Nat) (f : Bin) (x y : Arg) (yes : Nat)
    (v : Form) (args : ScalarC.Operands) (stmt : Vive.C.Statement) : Prop where
  scope : Scoped graph e.toProcedure
  applies : v.applies e pc dst f x y
  operands : (v.homes e).operands x y dst = some args
  captured : ∀ uses, Captured (plain uses stmt) (v.fragment f args yes)

theorem emitted (h : Scoped graph e.toProcedure) (prefix_ : Prefix e.layout.namePrefix)
    (alone : single e dst f x y yes) : ∃ stmt v args,
      Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window = .ok stmt ∧
      Issued graph e pc dst f x y yes v args stmt := by
  obtain ⟨v,applies,chosen⟩ := selected alone
  obtain ⟨args,link,parse⟩ := v.captures prefix_
  exact ⟨_,v,args,chosen,h,applies,link,parse⟩

theorem lowered (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (member : worker_ ∈ l.workerFrames) (prefix_ : Prefix (l.emitter worker_).layout.namePrefix)
    (alone : single (l.emitter worker_) dst f x y yes) : ∃ stmt v args,
      Instructions.emitOp (l.emitter worker_) plans pc (.bin f dst x y) yes no body gate fp window = .ok stmt ∧
      Issued l.graph (l.emitter worker_) pc dst f x y yes v args stmt :=
  emitted (prepared ran member) prefix_ alone

variable {store : Store} {addr : Address} {slots : Slots} {a b : UInt64}

theorem still_writable (hi : Writable store addr h r) (lo : Writable store addr l t) :
    Writable (written store addr h r n) addr l t := by
  obtain ⟨u,first⟩ := hi
  obtain ⟨v,last⟩ := lo
  by_cases same : addr h = addr l
  · rw [same,last] at first
    have eq := congrArg Cell.ty (Option.some.inj first)
    cases CType.fixed.inj eq
    exact ⟨some n,by simp [written,put,same]⟩
  · exact ⟨v,by simp [written,put,same,last]⟩

def save (store : Store) (addr : Address) (p : Place) (small : Bool) (v : UInt64) :=
  written store addr p (rep small) (kept small v)

theorem assign {s : State} (h : Agrees low (s.lookup addr) rhs a)
    (destination : Writable s.store addr slot (rep low)) :
    (Action.assign (.outer slot) rhs).exec addr k s =
      k { s with store := written s.store addr slot (rep low) (kept low a) } := by
  obtain ⟨_,n,eval,cast⟩ := h
  obtain ⟨_,ready⟩ := destination
  unfold Eval at eval
  rw [Action.exec,eval]
  simp [State.write,State.lookup,ready,cast,written,guard]

theorem Issued.step (cert : Issued graph e pc dst f x y yes v args stmt)
    (reach : Reachable graph policy root argv mem e.proc pc slots)
    (root_ : root ∈ graph.procs) (arity : argv.size = root.decl.args.length)
    (site : e.proc.code[pc]? = some (.step (.bin f dst x y) yes no))
    (lx : readArg slots x = .ok a) (ry : readArg slots y = .ok b)
    (l : v.input ((State.enter [] store).lookup addr) args.left a)
    (r : v.input ((State.enter [] store).lookup addr) args.right b)
    (dest : Writable store addr args.dst (rep (e.lowWords.contains dst))) :
    let u := f.eval a b
    let low := e.lowWords.contains dst
    advance graph policy ⟨e.proc,pc,slots⟩ [] m = .ok (.next ⟨e.proc,yes,slots.set! dst (some (.word u))⟩ [] m) ∧
    execText (plain uses stmt) addr store =
      some ⟨Vive.C.label yes,written store addr args.dst (rep low) (kept low u)⟩ := by
  have got : value slots (.binary f x y) = .ok (f.eval a b) := by
    simp [value,bind,Except.bind,pure,Except.pure,lx,ry]
  refine ⟨formula_advance (f := .binary f x y) site got,?_⟩
  have caps_ := bounds cert.scope reach root_ arity
  have match_ := Form.eval cert.applies caps_ lx ry l r
  rw [execText,(cert.captured uses).parse]
  exact assign (k := exitTo (Vive.C.label yes)) match_ dest

end ViveProofs.Renderer.Words.Width
