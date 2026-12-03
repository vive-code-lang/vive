-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Producer
import Vive.Core.Check.ReadOnly
import ViveProofs.Packages.Resolution.Headers
import ViveProofs.ControlFlow
import ViveProofs.Typing.Producer.Authority

/-! Ordinary procedures enter the resolved graph at instruction zero.
    A method or native declaration supplies its header in place of code. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

private def external_ (d : Proc) := d.nativeLeaf.isSome || d.isMethod

private theorem status {o : Admission.Origin} (ran : Admission.resolveBody p scope methods d = .ok b)
    (shape : o.Frame q (o.candidate b)) : external_ q.decl = external_ d := by
  have left := congrArg external_ shape.signature_frame
  have right := congrArg external_ (Admission.resolveBody_contract ran)
  change external_ q.decl = external_ b.decl at left
  rw [left]
  unfold Admission.declaredContract at right
  split at right <;> exact right

private theorem empty {o : Admission.Origin} (run : Admission.resolveBody p scope methods d = .ok b)
    (leaf : external_ d) : (o.candidate b).code = #[] := by
  unfold external_ at leaf
  simp only [Admission.resolveBody,leaf,if_true] at run
  repeat' split at run
  all_goals
    cases Except.ok.inj run
    simp only [Admission.Origin.candidate,Admission.Body.elaborate,leaf,if_true]

def CodeShape (q : CheckedProc) := if body q then 0 < q.code.size else q.code.isEmpty = true

theorem produced_code {o : Admission.Origin} (admit : o.Produces p mode except g) (hit : q ∈ g.procs) :
    CodeShape q := by
  unfold CodeShape
  split
  · rename_i has
    simp only [body,Bool.and_eq_true,Bool.not_eq_true'] at has
    exact (ControlFlow.produced admit hit has.1 has.2).entry
  rename_i header
  obtain ⟨d,_,b,run,shape⟩ := admit.frame hit
  have special : external_ d := by
    rw [←status run shape]
    unfold external_ body at *
    cases h : q.decl.nativeLeaf <;> cases k : q.decl.isMethod <;> simp [h,k] at *
  simp only [Array.isEmpty,ControlFlow.same_count shape,empty run special]
  rfl

theorem produced_callback {o : Admission.Origin} (ok : o.Produces raw mode excluded p) (mem : q ∈ p.procs)
    (hit : cb ∈ q.decl.callback.toList) :
    Found ((env p q.decl plan).callee cb.1) fun target => cb.2.length = target.params.length := by
  obtain ⟨d,inside,b,resolve,frame⟩ := ok.frame mem
  have decl := congrArg Proc.callback frame.decl
  change q.decl.callback = (o.candidate b).decl.callback at decl
  have scan : q.decl.callback = b.decl.callback := decl.trans (Admission.callback_eq b.elaborate_frame)
  obtain ⟨name,types⟩ := cb
  have pick : b.decl.callback = some (name,types) := by simpa [scan] using hit
  rcases Admission.resolveBody_callback resolve with same | ⟨_,_,key,_,method,used⟩
  · obtain ⟨t,got,arity⟩ := Check.declaration_callback ok.declarations inside (same.symm.trans pick)
    obtain ⟨worker,read,agree⟩ := ok.binds.find got
    have params := congrArg Proc.params agree
    change worker.decl.params = t.params at params
    exact ⟨worker.decl,by simp only [Vive.Core.Typing.env,read]; rfl,by simpa [params] using arity⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pick.symm.trans used))
    obtain ⟨worker,read,closed⟩ := Packages.Resolution.produced_target ok method
    exact ⟨worker.decl,by simp only [Vive.Core.Typing.env,read]; rfl,by simp [closed]⟩

theorem check_interface (done : Vive.Core.check raw = .ok p) (member : q ∈ p.procs) (plan : CallFrame.Plan) :
    Interface p plan q := by
  obtain ⟨_,ok⟩ := check_bodies done
  exact ⟨check_signatures done q member plan, check_readonly done q member,
    fun _ hit => produced_callback ok member hit,produced_code ok member⟩

theorem recheck_interface {image : KeyLower.ConcreteImage} (done : image.recheck = .ok p)
    (member : q ∈ p.procs) (roles : Signature (env p q.decl plan)) : Interface p plan q := by
  obtain ⟨_,ok⟩ := image.recheck_bodies done
  exact ⟨roles,image.recheck_readonly done q member,fun _ hit => produced_callback ok member hit,produced_code ok member⟩

theorem check_static_iff (done : Vive.Core.check raw = .ok p) :
    Static p plan ↔ Contracts.Authorizes p.records (requirements p plan) ∧ Sharing p plan ∧ Capabilities.Supported p :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,fun _ mem => check_interface done mem plan⟩⟩

end ViveProofs.Typing.Producer
