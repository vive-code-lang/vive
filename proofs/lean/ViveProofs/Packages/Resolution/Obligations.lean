-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Types
import Vive.Core.Requirements.Residuals
import Vive.Core.Check.Signatures

/-! In a graph that propagates requirements from shared generic bodies,
    the inferred residual properties hold on the concrete type arguments
    of every transitive invocation. -/
namespace ViveProofs.Packages.Resolution

open Vive.Core Instances
open Vive.Core.Typing (Formed Representation BindsTypes Duty)
open Requirements (Inference SuppliedArgs Valid Reduced)

def Discharged (r : Inference p observedInstances seed table) (i : ProcInstance) :=
  ∀ q, p.findProc? i.name = some q → SuppliedArgs p.records r.facts q.decl (q.decl.params.zip i.types)

theorem ClosedInput.discharged (h : ClosedInput p i) (r : Inference p observedInstances seed table) : Discharged r i := by
  obtain ⟨e,q,src,len⟩ := h
  intro d known
  cases Option.some.inj (src.symm.trans known)
  apply SuppliedArgs.closed
  simpa [e] using len.symm

private theorem closed_targets {m : MethodTable} (skip : m.preparesInstances = false) (name : String) :
    (get m name).receivers = [] ∧ (get m name).families = [] := by
  unfold get
  cases h : m.lookup name
  · exact ⟨rfl,rfl⟩
  have ok := List.any_eq_false.mp skip _ (lookup_mem h)
  simp only [Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,not_or,Decidable.not_not] at ok
  exact ⟨ok.1.2,Classical.byContradiction ok.2⟩

theorem direct_choice {p : Checked} (skip : p.methods.preparesInstances = false) (sel : p.selectMethod x = .ok i) :
    i = x ∨ i.types = [] := by
  obtain ⟨name,ts⟩ := x
  rcases chosen (requested sel) with h|⟨offer,row,pick⟩
  · exact .inl h
  obtain ⟨one,many⟩ := closed_targets skip name
  change Selects offer ts i at pick
  cases pick
  · exact .inr rfl
  · simp [Stored,one] at row
  · simp [Stored,many] at row

variable {r : Inference p observedInstances seed table}

theorem Discharged.valid (ready : Discharged r i) (ok : check raw = .ok p) (hit : p.findProc? i.name = some q)
    (formed : Representation p.records q.decl.params t) (kind : k ≠ Duty.object)
    (duty : Reduced p.records r.facts q.decl.name k t) : Valid p.records k (t.subst (q.decl.params.zip i.types)) :=
  (ready _ hit).valid (check_nominals ok) (check_nominal_types ok) formed kind duty

theorem Discharged.request (ready : Discharged r i) (ok : check raw = .ok p) (cb : CallbackTypes p)
    (inv : Requested p i dest) : Discharged r dest := by
  obtain ⟨o,made⟩ := check_bodies ok
  obtain ⟨dst,got,len⟩ := requested_arity made inv
  obtain ⟨q,found,n,ts,call,rfl⟩ := inv
  intro d h k kind v param req
  cases Option.some.inj (got.symm.trans h)
  have arity : ts.length = dst.decl.params.length := by simpa [ProcInstance.ofCall] using len
  have types := invoked_types made cb (findDecl?_member found).1 call
  obtain ⟨u,select,formed⟩ := (BindsTypes.zip arity types) _ param
  have label : dst.decl.name = n := (findDecl?_member got).2
  rw [label] at req
  have need := r.transfers (findDecl?_member found).1 call got (lookup_mem select) req
  have out := ready.valid ok found (.inr ⟨false,formed⟩) kind need
  let bs := q.decl.params.zip i.types
  have boundType : Formed (findDecl? p.records Record.name) dst.decl.params false (.var v) := .var param
  change Valid p.records k ((Ty.var v).subst (dst.decl.params.zip (ts.map (·.subst bs))))
  rw [boundType.composes ts arity bs, show (Ty.var v).subst (dst.decl.params.zip ts) = u by simp [Ty.subst,select]]
  exact out

theorem discharged (r : Inference p observedInstances seed table) (ok : check raw = .ok p) (callbacks : CallbackTypes p)
    (skip : p.methods.preparesInstances = false) (run : p.instancesFrom roots = .ok all)
    (inputs : ∀ i ∈ roots, Discharged r i) (need : Needed p roots i) : Discharged r i := by
  obtain ⟨_,made⟩ := check_bodies ok
  induction need with
  | root m => exact inputs _ m
  | call prior edge ih =>
    obtain ⟨q,found,_⟩ := ((covers run).resolved _ ((covers run).needed (.call prior edge))).1
    obtain ⟨req,wanted,sel⟩ := edge
    rcases direct_choice skip sel with rfl|empty
    · exact ih.request ok callbacks wanted
    exact ClosedInput.discharged ⟨empty,selected_arity made (requested_arity made wanted) sel found⟩ r

theorem Discharged.bound (ready : Discharged r i) (ok : check raw = .ok p) (hit : p.findProc? i.name = some q)
    (claim : (k,n) ∈ Requirements.bounds q.decl) :
    Valid p.records k.duty ((Ty.var n).subst (q.decl.params.zip i.types)) := by
  have valid := (check_signatures ok q (findDecl?_member hit).1 {}).2.2.2.1
  have fact := r.declared (findDecl?_member hit).1 claim
  simp only [Requirements.bounds,List.mem_append,List.mem_map,Prod.mk.injEq,exists_eq_right] at claim
  rcases claim with ⟨_,x,rfl,rfl⟩|⟨_,x,rfl,rfl⟩
  · exact ready _ hit .key (by decide) _ (valid _ (List.mem_append_left _ x)) fact
  · exact ready _ hit .order (by decide) _ (valid _ (List.mem_append_right _ x)) fact

theorem Discharged.declared (ready : Discharged r i) (ok : check raw = .ok p) (hit : p.findProc? i.name = some q) :
    Requirements.checkArguments p.records q.decl (q.decl.params.zip i.types) = .ok () := by
  unfold Requirements.checkArguments
  apply (ViveProofs.Packages.visits _).mpr
  rintro ⟨k,n⟩ bound
  have h := ready.bound ok hit bound
  simp only [Valid,Requirements.Property.duty_property] at h
  simp [Requirements.Property.check,h,pure,Except.pure]

end ViveProofs.Packages.Resolution
