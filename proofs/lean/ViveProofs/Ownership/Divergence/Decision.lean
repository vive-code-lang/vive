-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Divergence.Transitions

/-!
# Actions selected by an infinite physical execution

At a prepared native request the stream contains an actual reply.
For an indexed exchange or host comparison it contains a successful
primitive step. These observations supply the response used for
the next lexical action.
-/
namespace ViveProofs.Ownership.Divergence
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Owned.Exact
open ViveProofs.Divergence (Configuration Advances Segment Diverges)
variable {g : Checked} {ctx : Session g σ} {prog : Lexical.Owned.Exact.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}


def Dispatch (prog : Lexical.Owned.Exact.Program) (ctx : Session g σ) (a : Paths.Location σ) :=
  ∃ label b, Paths.Action ctx a label b ∧ label.visible prog ∧ Diverges g ctx.policy ctx.oracle (config b [])

def comparison : Op → Bool
  | .exchange .. | .host .. => true
  | _ => false

theorem performed {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step op y z))
    (valid : comparison op) (step : ViveProofs.Divergence.Continues g policy oracle (config a []) next_) :
    ∃ out, runOp policy a.slots a.mem op = .ok out := by
  obtain ⟨f,ks,m,h⟩ := next_
  change Provider.Step g policy oracle ⟨a.proc,a.pc,a.slots⟩ [] a.mem a.host (.next f ks m) h at step
  cases step with
  | ordinary raw =>
    cases result : runOp policy a.slots a.mem op with
    | ok value => exact ⟨_,rfl⟩
    | error err =>
      unfold comparison at valid
      split at valid <;> first | contradiction | simp [Machine.advance,fetch,result,bind,Except.bind] at raw
  | foreign call =>
    cases call with
    | dispatch site _ _ _ _ =>
      cases Option.some.inj (fetch.symm.trans site)
      contradiction

theorem operated {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step op y z))
    (ran : runOp ctx.policy a.slots a.mem op = .ok e) (single : Marked.effects a.proc op a.slots e = [r])
    (div : Diverges g ctx.policy ctx.oracle (config a [])) : Dispatch prog ctx a := by
  refine ⟨_,_,.op fetch ran single,rfl,?_⟩
  exact div.ordinary (Marked.stepOp fetch ran)

theorem compared {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.host (.textEq x y)) yes no))
    (div : Diverges g ctx.policy ctx.oracle (config a [])) : Dispatch prog ctx a := by
  obtain ⟨_,step,_⟩ := div.tail
  obtain ⟨e,run⟩ := performed fetch rfl step
  exact operated fetch run rfl div

theorem exchanged {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.exchange x (.lit i) y) yes no))
    (div : Diverges g ctx.policy ctx.oracle (config a [])) : Dispatch prog ctx a := by
  obtain ⟨_,step,_⟩ := div.tail
  obtain ⟨e,run⟩ := performed fetch rfl step
  exact operated fetch run rfl div

theorem native {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (actual,parents))) (found : Machine.findProc g name = .ok target)
    (leaf : target.decl.nativeLeaf = some fn) (div : Diverges g ctx.policy ctx.oracle (config a [])) : Dispatch prog ctx a := by
  obtain ⟨⟨f,ks,m,h⟩,step,tail⟩ := div.tail
  change Provider.Step g ctx.policy ctx.oracle ⟨a.proc,a.pc,a.slots⟩ [] a.mem a.host (.next f ks m) h at step
  cases step with
  | ordinary raw => simp [Machine.advance,fetch,prep,found,leaf,bind,Except.bind,throw] at raw
  | foreign call =>
    cases call with
    | dispatch site got lookup foreign reply =>
      exact ⟨_,_,.reply site got (.native lookup foreign reply),rfl,tail⟩

end ViveProofs.Ownership.Divergence
