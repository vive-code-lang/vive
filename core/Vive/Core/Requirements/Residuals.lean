-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Operators
import Vive.Core.Requirements.Substitution

/-! Recover each residual parameter obligation from feasible instructions
    and substitutions along ordinary calls and callback edges. -/
namespace Vive.Core.Requirements

open Typing (Duty Permit Representation)

def Reduced (rs : List Record) (facts : List Fact) (source : String) (k : Duty) (t : Ty) :=
  ∃ ns, k.property.parameters rs t = some ns ∧ ∀ n ∈ ns, Has facts source (.property k.property (.var n))

namespace Inference
variable (r : Inference p instances seeds table)

theorem emitted (proc : q ∈ p.procs) (seen : q.LocalBody) (live : ProcFlow.Visited q.code pc)
    (read_ : q.code[pc]? = some ins) (claim : Emits r.ctx q pc ins (k,t)) :
    Reduced p.records r.facts q.decl.name k t := by
  obtain ⟨s,u,site_,use_,goal⟩ := claim
  obtain ⟨b,hb,_,prep_,scan⟩ := r.sites proc
  obtain ⟨_,yes,keep⟩ := (prepared_uses prep_ scan).1 _ (selected seen live read_ site_ scan) _ use_
  exact property_reduced goal yes (fun f h => r.least.2.1.root _ hb f (keep f h))

private theorem invokes (proc : q ∈ p.procs) (call : q.Invokes name ts) (lookup : p.findProc? name = some target)
    (args : target.decl.params.zip ts ≠ []) :
    ∃ b ∈ r.bodies, ∃ loc, (name,Call.mk q.decl.name loc (target.decl.params.zip ts)) ∈ b.calls := by
  rcases call with ⟨has,_,_,_,_,_,live,read_⟩|⟨_,cb⟩
  · obtain ⟨b,hb,h⟩ := r.edge proc has live read_ lookup args
    exact ⟨b,hb,_,h⟩
  obtain ⟨b,hb,_,prep_,scan⟩ := r.sites proc
  obtain ⟨_,_,_,edges⟩ := prepared_inputs prep_ scan
  refine ⟨b,hb,q.decl.location,?_⟩
  rw [edges]
  apply List.mem_append_left
  have known : r.ctx.procs[name]? = some target := (Typing.Contracts.indexed p name).trans lookup
  cases ts <;> simp [callbackCalls,cb,getElem!_def,known] at *

theorem transfers (proc : q ∈ p.procs) (call : q.Invokes name ts) (lookup : p.findProc? name = some target)
    (arg : (n,u) ∈ target.decl.params.zip ts) (req : Has r.facts name (.property k.property (.var n))) :
    Reduced p.records r.facts q.decl.name k u := by
  obtain ⟨b,hb,loc,edge⟩ := r.invokes proc call lookup (List.ne_nil_of_mem arg)
  obtain ⟨f,m,key,goal⟩ := req
  obtain ⟨_,sent,kept⟩ := r.least.2.1.call b hb f m _ (key ▸ edge)
  exact forwarded_property goal arg sent kept

end Inference

def SuppliedArgs (rs : List Record) (facts : List Fact) (d : Proc) (binds : List (String × Ty)) :=
  ∀ (k : Duty), k ≠ .object → ∀ n ∈ d.params, Has facts d.name (.property k.property (.var n)) →
    Valid rs k ((Ty.var n).subst binds)

theorem SuppliedArgs.closed (h : d.params = []) : SuppliedArgs rs facts d bs := by simp [SuppliedArgs,h]

theorem SuppliedArgs.valid (h : SuppliedArgs rs facts d binds) (growth : Typing.Nominals.Admitted rs)
    (records : ∀ r ∈ rs, Typing.Nominal rs r) (formed : Representation rs d.params t)
    (kind : k ≠ Duty.object) (read : Reduced rs facts d.name k t) : Valid rs k (t.subst binds) := by
  obtain ⟨_,use_,residual⟩ := read
  exact specialize growth records formed kind use_ (fun n slot mem => h k kind n slot (residual n mem))

end Vive.Core.Requirements
