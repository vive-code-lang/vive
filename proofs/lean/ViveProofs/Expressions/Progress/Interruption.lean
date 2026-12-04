-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Reference
import Vive.Compiler.Correspondence.Lexical.SmallStep.Interruption
import Vive.Compiler.Correspondence.Lexical.SmallStep.Withheld

/-! Every reachable physical instruction can advance or has a
    prepared native invocation. The only possible block is a
    missing provider reply, also visible in the lexical source. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open ViveProofs.Divergence (CanBlock)
open Lexical (resultWidth)
open Lexical.Borrowed (start callArgs)
open Lexical.SmallStep (Inputs)
open Lexical.SmallStep.Requested (Pending missing)

variable {oracle : Provider.Oracle σ} {enabled nominal : Bool} {arbiter : Option String}
  (cert : Lexical.Borrowed.Certificate p g name target denials enabled nominal format arbiter)
  (input : Inputs cert xs) (host : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle))

private theorem prior {q : CheckedProc} (run : Provider.Prefix g policy oracle q args m h f ks mem st)
    (bad : CanBlock g policy oracle f ks mem st) : CanBlock g policy oracle (Machine.frame q args) [] m h := by
  induction run with
  | begin => exact bad
  | next _ go rec => exact rec (.next go bad)

private theorem unavailable (bad : Pending g policy oracle (missing oracle) q args m h) :
    CanBlock g policy oracle (Machine.frame q args) [] m h := by
  obtain ⟨f,ks,mem,state,path,_,_,_,_,_,_,_,_,site,prepared,_,_,found,native,no⟩ := bad
  refine prior path (.stop ?_)
  intro _ _ t
  cases t with
  | ordinary go => simp [Machine.advance,site,prepared,found,native,bind,Except.bind] at go
  | foreign called =>
    cases called with
    | dispatch at_ pre selected leaf offer =>
      cases Option.some.inj (site.symm.trans at_)
      cases Except.ok.inj (prepared.symm.trans pre)
      cases Except.ok.inj (found.symm.trans selected)
      cases Option.some.inj (native.symm.trans leaf)
      exact no ⟨_,_,offer⟩

include cert input host

theorem pending_iff :
    Pending g policy oracle (missing oracle) cert.entry.proc (callArgs xs (resultWidth cert.entry.proc)) m h ↔
      CanBlock g policy oracle (start cert.entry.proc xs (resultWidth cert.entry.proc)) [] m h := by
  refine ⟨unavailable,?_⟩
  have find {f ks mem st} (bad : CanBlock g policy oracle f ks mem st)
      (path : Provider.Prefix g policy oracle cert.entry.proc (callArgs xs (resultWidth cert.entry.proc)) m h f ks mem st) :
      Pending g policy oracle (missing oracle) cert.entry.proc (callArgs xs (resultWidth cert.entry.proc)) m h := by
    induction bad with
    | next go _ rec => exact rec (path.next go)
    | stop no =>
      rcases Lexical.SmallStep.Requested.prepared cert input host path with ⟨n,go⟩|⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,native,_⟩
      · exact (no _ _ (.ordinary go)).elim
      refine ⟨_,_,_,_,path,_,_,_,_,_,_,_,_,site,prep,_,_,found,native,?_⟩
      rintro ⟨_,_,ans⟩
      exact no _ _ (.foreign (.dispatch site prep found native ans))
  exact fun bad => find bad .begin

theorem blocks_iff :
    Lexical.SmallStep.Blocks ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs (mem,h) ↔
      CanBlock g policy oracle (start cert.entry.proc xs (resultWidth cert.entry.proc)) [] mem h :=
  (Lexical.SmallStep.Requested.blocks_iff cert input host).trans (pending_iff cert input host)

end ViveProofs.Expressions.Progress
