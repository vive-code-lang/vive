-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Reference
import ViveProofs.Expressions.Execution
import Vive.Compiler.Correspondence.Lexical.Hosted.Occupancy

/-! Typed replies to well-formed native invocations discharge the
    source response contract. A single-valued oracle also yields
    a unique lexical response at each call site. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (HostFrame)
open Lexical.SmallStep (Responsive)
open Lexical.Borrowed (Channel Executable)

structure Supplier (p : Checked) (enabled : Bool) (oracle : Provider.Oracle σ) : Prop where
  supplied : Provider.Supplies p oracle (Typed.Reply p.records)
  ready : enabled → ∀ m state, Typed.Responds p oracle m state

namespace Supplier
variable {p : Checked} {enabled : Bool} {oracle : Provider.Oracle σ}

theorem closed : Supplier p false (Provider.closed (σ := Unit)) :=
  ⟨Provider.closed_supplies _ _,by simp⟩

theorem conforms (s : Supplier p enabled oracle) : HostFrame.conforms p oracle := by
  intro n f picked args mem st val z size call
  obtain ⟨q,known,frm⟩ := HostFrame.selected picked
  have h := s.supplied n q _ known (HostFrame.leaf frm) _ mem st val z call (HostFrame.inputs frm size)
  exact HostFrame.typed_of_parameters frm h.2

theorem responsive (s : Supplier p enabled oracle) (yes : enabled) : Responsive p oracle := by
  rintro n f picked args size ⟨mem,st⟩
  obtain ⟨q,known,frm⟩ := HostFrame.selected picked
  obtain ⟨val,z,call⟩ := s.ready yes mem st n q _ _ known (HostFrame.leaf frm) (HostFrame.inputs frm size)
  exact ⟨some (f.packet val),(val.mem,z),size,val,call,s.conforms picked size call,rfl,rfl⟩

end Supplier

private theorem same {oracle : Provider.Oracle σ} (fixed : Provider.Functional oracle) {f : HostFrame}
    (x : f.response oracle args m v s) (y : f.response oracle args m w t) : v = w ∧ s = t := by
  obtain ⟨_,a,h,_,rfl,mem⟩ := x
  obtain ⟨_,b,k,_,rfl,other⟩ := y
  obtain ⟨rfl,host⟩ := fixed h k
  exact ⟨rfl,Prod.ext (mem.trans other.symm) host⟩

noncomputable def single {oracle : Provider.Oracle σ} (fixed : Provider.Functional oracle) (enabled : Bool) :
    Executable (.host enabled oracle) := by
  classical
  let ch := Channel.host enabled oracle
  let available (f : HostFrame) args m (v : Option Lexical.Packet × ch.carrier) := ch.external f args m v.1 v.2
  let choose f args m := if h : ∃ v, available f args m v then some h.choose else none
  refine {send := choose, propose := fun b x => some (Lexical.Task.answer b,x)
          admitted := by simp [Channel.host,Lexical.Launch.provider,Lexical.Launch.direct,eq_comm]
          received := ?_}
  intro f args m v z
  unfold choose
  split
  · rename_i h
    have reply := h.choose_spec
    constructor
    · intro eq
      rw [Option.some.inj eq] at reply
      exact reply
    · intro done
      obtain ⟨out,state⟩ := same (oracle := oracle) fixed reply.2 done.2
      exact congrArg some (Prod.ext out state)
  · rename_i h
    exact ⟨by simp,fun done => (h ⟨(v,z),done⟩).elim⟩

end ViveProofs.Expressions.Progress
