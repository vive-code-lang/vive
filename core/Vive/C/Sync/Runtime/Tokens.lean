-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Oracle
import Vive.C.Sync.Cancel.Receipt

/-! The actual raw atomic operation seen by a token wrapper determines the event in its journal. The resulting registry transition is the one used by the task-group proofs, and preserves the shared payload bank, share counts and caller memory. -/
namespace Vive.C.Sync.Runtime

open Core.Reference.Provider (Oracle)
open Core.Reference.Library
open Dialogue (Exchange Reported)
open Cancellation (Emitted Operation Change)
open TaskGroup (Store)
open Cancel (request Receipt)
variable {s : Installed text} {oracle : Oracle σ} {map : σ → Store}

private theorem request_ (got : Emitted x event) :
    ∃ (k : UInt64) (op : Operation), x.name = .external (request k none op).op.symbol ∧ x.inputs = (request k none op).args := by
  cases got
  case created | refused => exact ⟨0,.create,rfl,rfl⟩
  case cloned => exact ⟨_,.clone,rfl,rfl⟩
  case set => exact ⟨_,.request,rfl,rfl⟩
  case load => exact ⟨_,.check,rfl,rfl⟩
  case released => exact ⟨_,.release,rfl,rfl⟩

private theorem fixed (op : Operation) (k : UInt64) (a : Option UInt64) :
    (request k none op).op = (request k a op).op ∧ (request k none op).args = (request k a op).args := by
  cases op <;> exact ⟨rfl,rfl⟩

private theorem recorded (seen : Receipt id_ op resp event stop) :
    let q := request id_ alloc op
    Emitted ⟨.external q.op.symbol,q.args,resp.ok,q.raw resp.output⟩ event := by
  cases seen <;> constructor <;> rfl

private theorem identifies (a : Emitted x first) (b : Emitted x last) : first = last := by
  generalize eq : x = y at b
  cases a <;> cases b <;> simp_all [word]

theorem Implements.token (impl : Implements s ty oracle map) (given : Reported oracle m h x n k) (got : Emitted x event) :
    Change (map h).tokens event (map k).tokens ∧ (map k).bank = (map h).bank ∧ (map k).shares = (map h).shares ∧ n = m := by
  obtain ⟨key,op,name,args⟩ := request_ got
  rw [Reported,name,args] at given
  obtain ⟨alloc,a,q,t,decoded,pre,post,ready,ran,reply⟩ := impl.atomic given
  obtain ⟨same,inputs⟩ := fixed op key alloc
  rw [same,inputs,Atomic.Request.operands _ (Cancel.alloc op)] at decoded
  cases Option.some.inj decoded
  have state := s.atom.refines a.live ready
  rw [ran] at state
  obtain ⟨signal,stop,seen,move⟩ := Cancel.receipt ready state.symm
  have code : x = ⟨.external (request key alloc op).op.symbol,(request key alloc op).args,
        t.reply.ok,(request key alloc op).raw t.reply.output⟩ := by
    obtain ⟨tag,params,ok,results⟩ := x
    have hid := name.trans (congrArg (fun op : Atomic.Op => Dialogue.Target.external op.symbol) same)
    have slots := args.trans inputs
    rw [Dialogue.Exchange.mk.injEq]
    exact ⟨hid,slots,congrArg Core.Reference.Effect.ok reply,congrArg Core.Reference.Effect.slots reply⟩
  rw [code] at got
  have actual := identifies (recorded seen) got
  rw [pre,post,←actual]
  exact ⟨move,rfl,rfl,congrArg Core.Reference.Effect.mem reply⟩

end Vive.C.Sync.Runtime
