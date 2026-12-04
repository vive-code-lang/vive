-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec
import Vive.Core.Reference.Provider.Interruption.Reply

/-! An ordinary lexical invocation can block only at a prepared
    native request without a response. Retain the precise world
    at that point, including the receipts of earlier calls. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

open Lexical.SmallStep.Requested (missing)
open Lexical.Borrowed (callArgs)
open Lexical (resultWidth)
variable {o : Provider.Oracle σ} {en nom : Bool}

def lacking (o : Provider.Oracle σ) (z : World σ) : Watcher σ := fun key args w => w = z ∧ missing o key args w

theorem unresolved (c : Lexical.Borrowed.Certificate p g name target denials en nom format arbiter)
    (valid : Lexical.SmallStep.Inputs c xs) (provided : Lexical.Launch.supplies g arbiter (en → Lexical.HostFrame.conforms g o)) :
    Pending g policy o (lacking o (n,k)) c.entry.proc (callArgs xs (resultWidth c.entry.proc)) m h ↔
      Provider.Interrupted g policy o (Machine.frame c.entry.proc (callArgs xs (resultWidth c.entry.proc))) [] m h .blocked n k := by
  rw [Provider.Interrupted.blocked_iff]
  constructor
  · rintro ⟨f,ks,_,_,path,_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,eq,no⟩
    cases eq
    refine ⟨f,ks,path,(Provider.Blocked.native_iff site prep found leaf).mpr ?_⟩
    exact fun out h reply => no ⟨out,h,reply⟩
  · rintro ⟨f,ks,path,stuck⟩
    rcases Lexical.SmallStep.Requested.prepared c valid provided path with ⟨_,go⟩|⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,_⟩
    · exact (stuck (.ordinary go)).elim
    refine ⟨f,ks,n,k,path,_,_,_,_,_,_,_,_,site,prep,_,_,found,leaf,rfl,?_⟩
    rintro ⟨out,h,reply⟩
    exact stuck (.foreign (.dispatch site prep found leaf reply))

theorem retains (valid : Lexical.Launch.supplies g arbiter (en → Lexical.HostFrame.conforms g o)) :
    Lexical.Launch.supplies g arbiter (en → Lexical.HostFrame.conforms g (logging o)) := by
  have law : en → Lexical.HostFrame.conforms g (logging o) := by
    intro ok n f hit args m state out last size reply
    exact (Lexical.Launch.supplies.rest valid) ok hit size reply.1
  cases arbiter
  · exact law
  · exact ⟨valid.1,law⟩

end ViveProofs.Expressions.Behavior
