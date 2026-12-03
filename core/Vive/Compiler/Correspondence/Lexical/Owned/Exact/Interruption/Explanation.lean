-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Choice
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Matching

/-!
# Explaining each terminal fault or blocked state

The number of steps to the terminal occurrence decreases after
each call descent and each completed response. This gives a
lexical prefix ending at the precise failed request. The final
physical memory follows from its origin and suspended frames.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def Account (p : Program) (ctx : Session g σ) (a : Location σ) (cause : Incident) (n : Memory) (k : σ) :=
  ∃ events origin ks, Explained p ctx a events origin ks ∧ origin.cause = cause ∧ origin.final ks = n ∧ origin.host = k

private theorem extract (family : Family p g) (live : Active p ctx a) (run : Remaining ctx fuel a cause n k) :
    Account p ctx a cause n k := by
  induction fuel using Nat.strongRecOn generalizing a n with
  | ind fuel ih =>
    obtain ⟨member⟩ := live.checked
    obtain ⟨pc,s,_,_,bound,path⟩ := member.approaches live.running
    obtain ⟨f,le,rest⟩ := advance path run
    rcases choose (a := a.advance pc s) bound family rest with ⟨ori,ks,issue,same,mem,host⟩ | ⟨act,b,j,mem,go,vis,lt,suffix,eq⟩
    · exact ⟨[],ori,ks,.quiet path (.here issue),same,mem,host⟩
    · obtain ⟨events,origin,ks,proof,rfl,done,msg⟩ := ih j (by omega) (go.active family (live.advance path) vis) suffix
      refine ⟨_,origin,_,.quiet path (.go go vis proof),rfl,?_,msg⟩
      unfold Origin.final
      rw [Incident.settle_append,← Origin.final,done,eq]

theorem account_iff (family : Family p g) (live : Active p ctx a) : Account p ctx a cause n k ↔ Ended ctx a cause n k :=
  by
    constructor
    · rintro ⟨events,origin,ks,run,rfl,rfl,rfl⟩
      exact run.ended
    · rintro ⟨_,run⟩
      exact extract family live run

def Faults (p : Program) (supply : Supply σ) (issues : Failures σ) (a : Focus σ) (why : String) (k : σ) :=
  ∃ events origin, Reaches p supply issues a events origin ∧ origin.cause = .fault why ∧ origin.host = k

def Waits (p : Program) (supply : Supply σ) (issues : Failures σ) (a : Focus σ) (n : Memory) (k : σ) :=
  ∃ events origin, Reaches p supply issues a events origin ∧ origin.cause = .blocked ∧ origin.mem = n ∧ origin.host = k

theorem faults_iff (family : Family p g) (live : Active p ctx a) :
    Faults p (p.environment ctx) (SupplyFailure g ctx.policy ctx.oracle) (a.expose p) why k ↔
      ∃ n, Provider.Execution g ctx.policy ctx.oracle a.frame [] a.mem a.host (.fault why) n k := by
  constructor
  · rintro ⟨events,ori,path,eq,rfl⟩
    obtain ⟨ks,real⟩ := (observed_iff family live).mp path
    have ran := real.ended
    rw [eq] at ran
    exact ⟨_,Interrupted.fault_iff.mp ran⟩
  · rintro ⟨n,done⟩
    obtain ⟨ev,ori,_,proof,same,_,host⟩ := (account_iff family live).mpr (Interrupted.fault_iff.mpr done)
    exact ⟨ev,ori,proof.source family live,same,host⟩

theorem waits_iff (family : Family p g) (live : Active p ctx a) :
    Waits p (p.environment ctx) (SupplyFailure g ctx.policy ctx.oracle) (a.expose p) n k ↔
      Ended ctx a .blocked n k := by
  constructor
  · rintro ⟨events,ori,path,eq,rfl,rfl⟩
    obtain ⟨ks,real⟩ := (observed_iff family live).mp path
    simpa only [Origin.final,eq,Incident.settle] using real.ended
  · intro wait
    obtain ⟨ev,ori,_,proof,same,mem,host⟩ := (account_iff family live).mpr wait
    exact ⟨ev,ori,proof.source family live,same,by simpa only [Origin.final,same,Incident.settle] using mem,host⟩

theorem Reason.fault {issues : Failures σ} (issue : Reason p issues a origin) (eq : origin.cause = .fault why) :
    ∃ name, origin.target = .procedure name ∧ p.definition name = none ∧
      issues name origin.actual a.mem a.host (.fault why) origin.mem origin.host := by
  cases issue with
  | call _ ext found => cases eq; exact ⟨_,rfl,ext,found⟩
  | item => cases eq
  | text => cases eq

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
