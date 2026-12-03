-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Port

/-! A token observer associates a marked event with each
    actual atomic request under the declared ABI. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Cancellation (Emitted Response packed)
open Dialogue (Published visible)
variable {op : Cancellation.Operation} {id : UInt64}

def note : Cancellation.Event → List Mark
  | .created _ => [.other]
  | e => [.atomic e]

private theorem detected (h : Emitted x e) : reported x = note e := by
  cases h <;> try rfl
  case load got =>
    change (match (_ : Option Value) with | some (.word n) => [Mark.atomic (.load _ n)] | _ => [.other]) = _
    rw [got]; rfl

class TokenObserver (o : Observe Mark) : Prop where
  silent : Interleaving.CallTree.Quiet o
  reads : ∀ {decl : Proc} {args m out symbol event}, decl.nativeLeaf = some (.external symbol) →
    Emitted ⟨.external symbol,args,out.ok,out.slots⟩ event → o.answer decl args m out = note event

instance : TokenObserver observe where
  silent := quiet
  reads := by intro decl args m out symbol event loc sent; simp only [observe,loc]; exact detected sent

variable {o : Observe Mark} [TokenObserver o]

abbrev observedCall (o : Observe Mark) (d : Driver σ) (p) (policy) (q) (args) := Eval o d p policy (Machine.frame q args)

private theorem emitted (h : Emitted x e) (sent : Dialogue.Reported (Interleaving.CallTree.port d o) {} [] x {} log) :
    log = note e := by
  obtain ⟨target,args,ok,slots⟩ := x
  cases target <;> try contradiction
  obtain ⟨decl,mem,_,out,_,name,_,eq,rfl⟩ := sent
  obtain ⟨rfl,rfl,_⟩ := Effect.mk.inj eq
  exact TokenObserver.reads name h

theorem sensed (pub : Provider.Supplies p (oracle d) Published) (f : Atomic p dst op) (r : Selection p f.name)
    (actual : observedCall o d p policy f.proc (op.arguments id) log tag slots) :
    ∃ e, Response id op e (visible (op.arguments 0).size (.returned tag slots)) ∧ log = note e := by
  have abi := publication (o := o) pub
  have path := r.replay f.found (by simp [f.ordinary]) TokenObserver.silent actual {}
  obtain ⟨_,raw⟩ := path.withLog Dialogue.emitted []
  obtain ⟨e,x,rfl,sent,resp⟩ := Cancellation.Operation.recorded f.cert abi raw
  have reports := (Cancellation.Operation.realized f.cert abi raw).replies f.cert.2.native
  rw [f.size] at resp
  exact ⟨e,resp,emitted sent reports.single⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
