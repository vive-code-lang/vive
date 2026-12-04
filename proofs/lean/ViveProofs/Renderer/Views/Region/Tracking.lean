-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Protocol
import ViveProofs.Renderer.Views.Region.Sites
import Vive.Core.Reference.Provider.Invocation
import Vive.Core.Reference.SlotTransfer

/-!
# Retaining the typed position of a collapsed invocation

A completed reference activation of an isolated worker ends at
one of its real return sites. Its selected numerical leaf supplies
both the declared physical layout and a staged history edge.
These facts let the enclosing group restore its suspended caller.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Region (localOp CheckedBody cycle)
open Native.ViewC.Group (StagedPath Member)
open Provider (Step Execution)
open Machine (Frame Next)
open C.Views.Ambient (Services)
variable {pc : Nat} {initial : Slots} {p : Checked} {q : CheckedProc} {policy : RunPolicy} {env : Services σ}
variable {f : Member p ds} {r : C.Views.Region.Routine} {registry : Native.ViewC.Foreign.Catalog}

private theorem regular {op : Op} (good : localOp op) (ins : q.code[pc]? = some (.step op y n))
    (effect : runOp policy s m op = .ok out) :
    Machine.advance p policy ⟨q,pc,s⟩ [] m = .ok (.next ⟨q,if out.ok then y else n,out.slots⟩ [] out.mem) := by
  unfold localOp at good
  split at good <;> first | contradiction | simp [Machine.advance,ins,effect,bind,Except.bind,pure,Except.pure]

private theorem actual (raw : Machine.advance p policy frame_ [] m = .ok next_)
    (h : Step p policy oracle frame_ [] m st later mid) : later = next_ := by
  cases h with
  | ordinary ran => exact Except.ok.inj (ran.symm.trans raw)
  | foreign call => exact (call.no_ordinary _ _ raw).elim

structure Position (p : Checked) (root : String) (notes : Core.Typing.Notes) (policy : RunPolicy)
    (q : CheckedProc) (start : Slots) (pc : Nat) (s : Slots) : Prop where
  typed : Typed.Active p root notes policy q start pc s
  history : StagedPath p policy q start pc s

abbrev Located (P : Nat → Slots → Prop) (q : CheckedProc) (frame_ : Frame) (ks : List Machine.Continuation) :=
  ∃ pc s, frame_ = ⟨q,pc,s⟩ ∧ ks = [] ∧ P pc s

def Returned (P : Nat → Slots → Prop) (q : CheckedProc) : Machine.Stop → Prop
  | .returned ok slots => ∃ pc, q.code[pc]? = some (.ret ok) ∧ P pc slots
  | .fault _ => True

def Tracks (P : Nat → Slots → Prop) (q : CheckedProc) : Next → Prop
  | .next frame_ ks _ => Located P q frame_ ks
  | .stop r _ => Returned P q r

variable (t : CheckedBody f r) (typed : Core.Typing.WellTyped p root notes)
  (control : Typed.Dispatch p root notes) (concrete : Typed.Instantiated p root notes)
include t typed control concrete

private theorem tracks (cur : Position p root notes policy f.proc initial pc s)
    (h : Step p policy (Native.ViewC.Ambient.serve registry env) ⟨f.proc,pc,s⟩ [] m st next mid) :
    Tracks (Position p root notes policy f.proc initial) f.proc next := by
  obtain ⟨_,_,ins,hit,_⟩ := Typed.site typed cur.typed.position.reached
  have valid :=  site t.isolated hit
  cases ins with
  | fault =>
    cases h with
    | ordinary run =>
      simp [Machine.advance,hit,pure,Except.pure] at run
      subst next
      trivial
    | foreign call =>
      cases call with
      | dispatch seen => simp [hit] at seen
  | ret ok =>
    have raw : Machine.advance p policy ⟨f.proc,pc,s⟩ [] m = .ok (.stop (.returned ok s) m) := by
      simp [Machine.advance,hit,pure,Except.pure]
    rw [actual raw h]
    exact ⟨pc,hit,cur⟩
  | jump to_ =>
    have raw : Machine.advance p policy ⟨f.proc,pc,s⟩ [] m = .ok (.next ⟨f.proc,to_,s⟩ [] m) := by
      simp [Machine.advance,hit,pure,Except.pure]
    rw [actual raw h]
    exact ⟨_,_,rfl,rfl,cur.typed.jump typed control hit,.jump cur.history hit⟩
  | step op y n =>
    rcases valid.2.2 with primitive|⟨args,rfl⟩
    · obtain ⟨out,ran,act⟩ := activeStep (m := m) (local_atom primitive) typed control cur.typed hit
      rw [actual (regular primitive hit ran) h]
      exact ⟨_,_,rfl,rfl,act,.op cur.history hit ran⟩
    let code := cycle t.body
    have found : p.findProc? code.key = some code.callee := by
      have selected := code.resolved
      unfold Machine.findProc at selected
      split at selected <;> try contradiction
      rename_i q h_
      cases Except.ok.inj selected
      exact h_
    have lookup : p.procs.find? (·.decl.name == code.key) = some code.callee := by simpa using found
    obtain ⟨out,served,rfl⟩ := (Step.native_iff hit SlotTransfer.prepare code.resolved code.leaf).mp h
    obtain ⟨params,stage⟩ := supplied found code.leaf t.declared served
    have promise : Typed.PromisedExit code.callee.decl (SlotTransfer.actuals s args) out.ok out.slots := by
      simp [Typed.PromisedExit,Proc.withoutRefusal,code.leaf]
    exact ⟨_,_,rfl,rfl,cur.typed.foreign typed control concrete hit SlotTransfer.prepare lookup code.leaf promise params,
      .native cur.history hit SlotTransfer.prepare lookup code.leaf stage⟩

private theorem follow (run : Execution p policy (Native.ViewC.Ambient.serve registry env) frame_ ks m st out mem last)
    (at_ : Located (Position p root notes policy f.proc start_) f.proc frame_ ks) :
    Returned (Position p root notes policy f.proc start_) f.proc out := by
  induction run with
  | stop edge =>
    obtain ⟨_,_,rfl,rfl,prior⟩ := at_
    exact tracks t typed control concrete prior edge
  | next first _ ih =>
    obtain ⟨_,_,rfl,rfl,prior⟩ := at_
    exact ih (tracks t typed control concrete prior first)

theorem returned (cur : Position p root notes policy f.proc initial pc s)
    (run : Execution p policy (Native.ViewC.Ambient.serve registry env) ⟨f.proc,pc,s⟩ [] m st (.returned ok out) after last) :
    ∃ ret, f.proc.code[ret]? = some (.ret ok) ∧ Position p root notes policy f.proc initial ret out :=
  follow t typed control concrete run ⟨_,_,rfl,rfl,cur⟩

end ViveProofs.Renderer.Views.Region
