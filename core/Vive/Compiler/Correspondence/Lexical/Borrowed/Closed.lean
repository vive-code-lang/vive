-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! Closing the external channel projects a host execution to byte
    memory. The host component is constant along the entire call tree. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Borrowed

def keepHost (reply : Region.Meaning Event Memory) : Region.Meaning Event (World σ) := fun e a z => reply e a.1 z.1 ∧ z.2 = a.2

theorem trace_host {r : Region.Meaning Event Memory} (tr : Region.Trace (keepHost r) a log b) :
    Region.Trace r a.1 log b.1 ∧ b.2 = a.2 := by
  induction tr with
  | nil => exact ⟨.nil,rfl⟩
  | cons h _ ih => exact ⟨.cons h.1 ih.1,ih.2.trans h.2⟩

theorem supplyHost {r : Region.Meaning Event Memory} (tr : Region.Trace r a log b) :
    Region.Trace (keepHost r) (a,h) log (b,h) := by
  induction tr with
  | nil => exact .nil
  | cons h _ ih => apply Region.Trace.cons _ ih; exact ⟨h,rfl⟩

def keep (r : Behavior) : Behavior (World σ) := fun key args a v b => r key args a.1 v b.1 ∧ b.2 = a.2

namespace Program
variable (p : Borrowed.Program) (oracle : Provider.Oracle σ)

theorem reply_keep :
    (p.on (.host false oracle)).reply (keep r) d env = keepHost (p.reply r d env) := by
  funext e a b
  rcases a with ⟨m,x⟩; rcases b with ⟨s,z⟩
  rcases e with ⟨key,ws,out⟩
  apply propext
  cases key with
  | foreign => simp [reply,Channel.host,Channel.closed,keepHost]
  | launch => simp [reply,on,keepHost,Launch.provider,Launch.direct,and_assoc]
  | procedure =>
    constructor
    · rintro ⟨n,f,args,res,seen,ok,ls,run,e⟩
      exact ⟨⟨n,f,args,res,seen,ok,ls,run⟩,e⟩
    · rintro ⟨⟨n,f,args,res,seen,ok,ls,run⟩,e⟩
      exact ⟨n,f,args,res,seen,ok,ls,run,e⟩
  | access n k =>
    cases h : env n with
    | none => simp [reply,keepHost,h]
    | some d' =>
      simp [reply,keepHost,h,and_assoc]
      exact fun _ => Channel.host_perform

theorem activation_keep :
    (p.on (.host false oracle)).activation (keep r) = keep (p.activation r) := by
  funext key args a v b
  rcases a with ⟨m,x⟩; rcases b with ⟨s,z⟩
  apply propext
  constructor
  · rintro ⟨fn,words,ctx,log,found,params,body,seen⟩
    rw [reply_keep] at seen
    obtain ⟨trace,eq⟩ := trace_host seen
    exact ⟨⟨fn,words,ctx,log,found,params,body,trace⟩,eq⟩
  · rintro ⟨⟨fn,words,ctx,log,found,params,body,trace⟩,rfl⟩
    refine ⟨fn,words,ctx,log,found,params,body,?_⟩
    rw [reply_keep]
    exact supplyHost trace

theorem tree_keep (n : Nat) : (p.on (.host false oracle)).tree n = keep (p.tree n) := by
  induction n with
  | zero => funext k xs a y b; simp [tree,keep]
  | succ n ih => rw [tree,ih,activation_keep,tree]

theorem produces_keep : (p.on (.host false oracle)).produces = keep p.produces := by
  funext k xs a y b
  simp [produces,tree_keep,keep,exists_and_right]

end Program
end Borrowed

end Vive.Compiler.Correspondence.Lexical
