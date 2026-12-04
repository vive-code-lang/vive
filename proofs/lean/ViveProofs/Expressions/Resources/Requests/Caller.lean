-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Physical
import ViveProofs.Divergence.Caller

/-! A request under a saved caller belongs either to the callee
    or to the caller after its child has returned. In both cases
    the remaining prefix length bounds further descent. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open ViveProofs.Divergence (resume)
variable {x y : Configuration σ} {o : Provider.Oracle σ} {w : Watcher σ}

theorem Until.under (h : Until g policy o w n x) (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Until g policy o w n (x.under saved ks) := by
  induction h with
  | here p => exact .here p
  | step s _ ih => exact .step (s.under saved ks) ih

theorem Seen.under (h : Seen g policy o w x) (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Seen g policy o w (x.under saved ks) := by
  obtain ⟨n,r⟩ := h
  exact ⟨n,r.under saved ks⟩

def Returned (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ) (x : Configuration σ)
    (saved : Machine.Continuation) (ks : List Machine.Continuation) (n : Nat) :=
  ∃ ok raw mem host fuel, Provider.Execution g policy o x.frame x.stack x.memory x.host (.returned ok raw) mem host ∧
    fuel < n ∧ Until g policy o w fuel (resume saved ks ok raw mem host)

theorem Until.separate (run : Until g policy o w n (x.under saved ks)) :
    Until g policy o w n x ∨ Returned g policy o w x saved ks n := by
  generalize eq : x.under saved ks = init at run
  induction run generalizing x with
  | here p => cases eq; exact .inl (.here p)
  | step move path ih =>
    cases eq
    rcases move.separated with ⟨s,inner,same⟩|⟨ok,out,m,h,last,rfl⟩
    · rcases ih same with go|⟨_,_,_,_,_,returned,lt,more⟩
      · exact .inl (.step inner go)
      · exact .inr ⟨_,_,_,_,_,.next inner returned,by omega,more⟩
    · exact .inr ⟨ok,out,m,h,_,.stop last,Nat.lt_succ_self _,path⟩

end Requests

end ViveProofs.Expressions.Resources
