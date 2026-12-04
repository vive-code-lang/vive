-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Physical

/-! The physical policy in the requirement solver is determined
    by one projection for the entire invocation. Each of its
    permissions originates in the lexical policy and selects the
    position of that argument in the lowered callee. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Effects (Permit)
open CoreSyntax.Linked (AuthoredWorker PolicySite)
open Call.Forwarding (inputs atLine Selected)

def physical (c : Nat) (p : Permit) : Permit :=
  if c = 0 then p else Children.shifted c p

def permissions (c : Nat) (ps : List Permit) :=
  (ps.filter (fun p => c ≤ p.slot)).map (physical c)

theorem named (h : q ∈ permissions count ps) : ∃ p ∈ ps, count ≤ p.slot ∧ q = physical count p := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨raw,ord⟩ := List.mem_filter.mp hit
  exact ⟨p,raw,of_decide_eq_true ord,rfl⟩

theorem permissions_self (ps) : permissions 0 ps = ps := by
  have id_ : physical 0 = id := by funext _; rfl
  simp [permissions,id_]

theorem permissions_projected (nz : c ≠ 0) (h : Children.Projection c ps qs) : permissions c ps = qs := by
  unfold permissions
  induction h with
  | nil => rfl
  | child valid _ ih => simpa [Nat.not_le_of_lt valid.1] using ih
  | ordinary n _ ih => simp [n,physical,nz,ih]

theorem Corresponds.permissions (h : Corresponds d v inv ps qs) : ∃ n, n ≤ 2 ∧ qs = Binding.permissions n ps := by
  cases h with
  | same => exact ⟨0,by decide,(permissions_self ps).symm⟩
  | child n _ _ _ _ _ _ _ _ schedule projected =>
    have range : n ≠ 0 ∧ n ≤ 2 := by cases schedule <;> decide
    exact ⟨n,range.2,(permissions_projected range.1 projected).symm⟩

theorem Receipt.authority {w : AuthoredWorker ms v m d p} {out : Published raw g p}
    {site : PolicySite w i row op dst args} (r : Receipt out site.emitted site.policy) (mono : p.params = []) :
    ∃ n, n ≤ 2 ∧ r.permits = permissions n site.policy ∧
      Resources r.result.review.trace.ctx r.result.review.app (permissions n site.policy) ∧
      ∀ q ∈ r.permits, ∃ permit ∈ site.policy, Selected (inputs (atLine site.previous) site.slots) op permit ∧
        n ≤ permit.slot ∧ q = physical n permit := by
  obtain ⟨n,bound,derived⟩ := r.projected.permissions
  refine ⟨n,bound,derived,?_,fun q mem => ?_⟩
  · rw [←derived]
    exact r.resources mono
  · obtain ⟨orig,hit,index,eq⟩ := Binding.named (derived ▸ mem)
    exact ⟨orig,hit,site.supplied orig hit,index,eq⟩

end ViveProofs.CoreSyntax.Policy.Binding
