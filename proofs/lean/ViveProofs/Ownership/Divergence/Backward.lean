-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Divergence.Decision

/-!
# From an instruction stream to lexical divergence

The current member reaches a public action after finitely many
silent instructions. Its chosen native reply, local call, release
or value operation advances the source. When a local invocation
diverges, its retained body becomes the new focus or its opaque
boundary supplies the divergence.
-/
namespace ViveProofs.Ownership.Divergence
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Owned.Exact
open ViveProofs.Divergence (Configuration Advances Segment Diverges)
variable {g : Checked} {ctx : Session g σ} {prog : Lexical.Owned.Exact.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}


private def Ready (prog : Lexical.Owned.Exact.Program) (ctx : Session g σ) (a : Paths.Location σ) :=
  Paths.Outside prog (Busy g ctx.policy ctx.oracle) (a.expose prog) ∨ Dispatch prog ctx a

private theorem invocation {a : Paths.Location σ} (query : (a.expose prog).next prog (.request (.procedure name) actual))
    (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (actual,parents))) (found : Machine.findProc g name = .ok target)
    (div : Diverges g ctx.policy ctx.oracle (config a [])) : Ready prog ctx a := by
  cases leaf : target.decl.nativeLeaf with
  | some fn => exact .inr (native fetch prep found leaf div)
  | none =>
    have local_ : target.decl.nativeLeaf.isSome = false := by simp [leaf]
    let call := saved a args parents y z
    let child : Configuration σ := ⟨Machine.frame target actual,[],a.mem,a.host⟩
    have inner : Diverges g ctx.policy ctx.oracle (child.under call []) :=
      div.ordinary (Marked.stepCall fetch prep found local_)
    rcases Diverges.under_iff.mp inner with childDiv | ⟨ok,out,n,k,ret,later⟩
    · cases own : prog.definition name with
      | none => exact .inl ⟨name,actual,query,own,target,found,local_,childDiv⟩
      | some _ => exact .inr ⟨_,_,.enter fetch prep found local_,by simp [Paths.Event.visible,own],childDiv⟩
    · obtain ⟨_,seen⟩ := Marked.History.ofExecution ret
      obtain ⟨_,details⟩ := recorded seen
      exact .inr ⟨_,_,.reply fetch prep (.worker found local_ ⟨_,_,details⟩),rfl,later⟩

private theorem atBoundary (family : Family prog g) (live : Paths.Active prog ctx a)
    (here : Boundary prog a.name ctx a.proc a.pc a.slots a.mem point)
    (div : Diverges g ctx.policy ctx.oracle (config a [])) : Ready prog ctx a := by
  obtain ⟨member⟩ := live.checked
  have query := here.next member family.aligned live.running
  cases here with
  | ret fetch =>
    rename_i bit
    have end_ : Machine.advance g ctx.policy a.frame [] a.mem = .ok (.stop (.returned bit a.slots) a.mem) := by
      simp [Machine.advance,Paths.Location.frame,fetch,pure,Except.pure]
    exact (div.noStop end_).elim
  | item site _ => exact .inr (exchanged site div)
  | text site => exact .inr (compared site div)
  | release site ran _ _ one _ => exact .inr (operated site ran one div)
  | call site prep found => exact invocation query site prep found div

theorem backward (family : Family prog g) (active : Paths.Active prog ctx a)
    (div : Diverges g ctx.policy ctx.oracle (config a [])) :
    Forever prog ctx (a.expose prog) := by
  let live := fun b => ∃ t, Paths.Active prog ctx t ∧ Diverges g ctx.policy ctx.oracle (config t []) ∧ t.expose prog = b
  apply Paths.Diverges.coinduct (live := live) ⟨a,active,div,rfl⟩
  rintro _ ⟨loc,ok,inf,rfl⟩
  obtain ⟨member⟩ := ok.checked
  obtain ⟨pc,s,point,_,fetch,trail⟩ := member.approaches ok.running
  have here := ok.advance trail
  rcases atBoundary family here fetch (follow trail inf) with out | ⟨label,b,moved,vis,later⟩
  · exact .inl (.inr out)
  · exact .inr ⟨label.expose prog,b.expose prog,by simpa using Paths.Action.source family moved here vis,
      b,moved.active family here vis,later,rfl⟩

end ViveProofs.Ownership.Divergence
