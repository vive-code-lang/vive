-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Checked
import Vive.Core.Parallel.Grants

/-! Follow the complete physical binding at the issued call PC.
    The selector words remain in source order. Branch labels are
    symbolic through argument preparation and optional cleanup. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Vive.Source (Invocation)
open Check (Continuation)
open Diagnostics.Sites (Path)
open Vive.Core.Parallel.Grant (requested)

variable {o : Admission.Origin} {s : Diagnostics.Sites.Path o}

private theorem restore {x y : Line} (eq : metadata x = metadata y) (kind : x.content = c) :
    x = {y with content := c} := by
  rw [←kind]
  exact congrArg (fun l : Line => {l with content := x.content}) eq

theorem Route.payload (r : Route s q i ln) :
    ∃ operands cleanup, let v := Transport.sent r.invocation operands cleanup
      let line := {(annotated r.choice.decl ln) with content := .invoke v}
      r.row = Refusal.rewrite (if o.scope.closed.contains s.prepared.decl.name
        then Admission.routedLine r.preparedPC line else line) ∧ r.edge = v.edge := by
  obtain ⟨row,index,note,inv,ops,clear,src,call_,edge⟩ := r.plan.written
  have eq := Option.some.inj (Except.ok.inj (src.symm.trans r.read))
  subst inv
  have written := restore note call_
  have key := r.site.resolved.1
  have site := o.scope.lineAt s.prepared r.preparedPC
  rw [index] at site
  let row' := if o.scope.closed.contains s.prepared.decl.name then Admission.routedLine r.preparedPC row else row
  have hit : (o.scope.apply s.prepared).decl.body[r.preparedPC]? = some row' := by
    by_cases h : o.scope.closed.contains s.prepared.decl.name <;>
      simpa only [row',h,Bool.false_eq_true,↓reduceIte,Option.map,id] using site
  have actual : s.resolver.decl.body[r.preparedPC]? = some (Refusal.rewrite row') := (Refusal.expanded _).original hit
  refine ⟨ops,clear,?_,edge⟩
  rw [Option.some.inj (key.symm.trans actual)]
  dsimp only [row']
  rw [written]

/-- Propagation is the single continuation expanded to a shared refusal block. -/
def OrdinaryExit (edge : Continuation) := edge ≠ .propagate

theorem OrdinaryExit.sent {inv : Invocation} (safe : OrdinaryExit inv.edge) (args) (cleanup) : OrdinaryExit (Transport.sent inv args cleanup).edge := by
  obtain ⟨_,_,edge⟩ := inv
  cases cleanup <;> cases edge <;> first | exact safe | exact fun h => nomatch h

theorem OrdinaryExit.stable {inv : Invocation} (safe : OrdinaryExit inv.edge) (src : Line) :
    Refusal.rewrite {src with content := .invoke inv} = {src with content := .invoke inv} := by
  have suffix : ¬Check.refusalRequest {src with content := .invoke inv} := by
    obtain ⟨name,binding,edge⟩ := inv
    cases edge <;> first | exact fun _ => safe rfl | exact fun h => Bool.noConfusion h
  rw [Refusal.rewrite,if_neg suffix]

theorem Route.carried (r : Route s q i ln) (safe : OrdinaryExit r.invocation.edge) :
    ∃ operands cleanup, let v := Transport.sent r.invocation operands cleanup
      q.decl.body[r.pc]? = some {(annotated r.choice.decl ln) with content := .invoke v} ∧ r.edge = v.edge := by
  obtain ⟨args,cleanup,eq,edge⟩ := r.payload
  have keep : Admission.routedLine r.preparedPC {(annotated r.choice.decl ln) with content := .invoke (Transport.sent r.invocation args cleanup)}
      = {(annotated r.choice.decl ln) with content := .invoke (Transport.sent r.invocation args cleanup)} := by
    have ok := safe.sent args cleanup
    unfold Admission.routedLine
    dsimp only
    split <;> first | contradiction | rfl
  rw [keep,ite_self,(safe.sent _ _).stable] at eq
  exact ⟨args,cleanup,r.output.1.trans (congrArg some eq),edge⟩

theorem Route.claims (r : Route s q i ln) (safe : OrdinaryExit r.invocation.edge) :
    requested q r.pc = r.invocation.binding.grants := by
  obtain ⟨args,cleanup,idx,_⟩ := r.carried safe
  rw [requested,idx]
  rfl

theorem Route.request (r : Route s q i ln) (call_ : ln.content = .invoke inv) : r.invocation = inv := by
  have eq := r.read
  rw [call_] at eq
  exact (Option.some.inj (Except.ok.inj eq)).symm

theorem Published.worker {pc : Nat} (p : Published o g d) (site : d.body[pc]? = some ln)
    (call_ : ln.content = .invoke inv) (edge : OrdinaryExit inv.edge) :
    ∃ r : Route p.path p.proc pc ln, r.invocation = inv ∧ requested p.proc r.pc = inv.binding.grants := by
  obtain ⟨r⟩ := p.route site (.call call_)
  have read := r.request call_
  refine ⟨r,read,?_⟩
  rw [←read] at edge ⊢
  exact r.claims edge

end ViveProofs.CoreSyntax.Policy.Transport
