-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises.Integer
import Vive.Core.Result.Lists

/-! Replacement preserves every legal caller's integer domain. A saved
    predicate guarded by a particular dispatch never justifies a demand
    outside that dispatch. -/
namespace ViveProofs.Packages.Contracts.Integer
open Vive.Core Vive.Compiler.Package.Promises IntegerNeed

private theorem every (r : IntRep) : r ∈ reps := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> decide

def Entails (old : List IntegerNeed) (need : IntegerNeed) :=
  ∀ r c, c ∈ claims r need.limit →
    ∃ a ∈ old, a.applies need ∧ ∃ p ∈ claims r a.limit, p.implies c

private theorem covered_iff : covered old need ↔ Entails old need := by
  simp [covered,Entails,List.all_eq_true,List.any_eq_true,every,and_assoc]

private theorem member (h : n ∈ old) : Entails old n := by
  intro r c hit
  refine ⟨n,h,by simp [applies,List.all_eq_true],c,hit,?_⟩
  cases c <;> simp [Claim.implies]

theorem checked : check old cur msg = .ok () ↔ ∀ n ∈ cur, Entails old n := by
  unfold check
  rw [Result.forM_ok_iff]
  simp [Bool.or_eq_true,covered_iff,pure,Except.pure,throw,throwThe]
  exact ⟨fun h n hn => if hit : n ∈ old then member hit else h n hn hit, fun h n hn _ => h n hn⟩

private theorem scope (a : applies p q) (b : applies q n) : applies p n := by
  simp only [applies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at *
  exact ⟨a.1.trans b.1, fun g h => b.2 g (a.2 g h)⟩

private theorem follows (a : Claim.implies p q) (b : q.implies c) : p.implies c := by
  cases p <;> cases q <;> cases c <;> simp_all [Claim.implies] <;> omega

theorem Entails.trans (a : ∀ n ∈ mid, Entails old n) (b : Entails mid need) : Entails old need := by
  intro r c hit
  obtain ⟨n,hn,hn',p,hp,imp⟩ := b r c hit
  obtain ⟨m,hm,hm',q,hq,prior⟩ := a n hn r p hp
  exact ⟨m,hm,scope hm' hn',q,hq,follows prior imp⟩

variable {ty : Ty}

def Holds (ty : Ty) (d : IntDomain) : Claim → Prop
  | .excluded => False
  | .width => (ty matches .integer (.interval ..)) = false
  | .lower bound => d.lo ≤ bound
  | .upper bound => bound ≤ d.hi

private theorem retained (imp : Claim.implies p c) (h : Holds ty d p) : Holds ty d c := by
  cases p <;> cases c <;> simp_all [Claim.implies,Holds] <;> omega

def Legal (d : IntDomain) := d.rep.lower ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi ≤ d.rep.upper

private theorem exact_bits (h : Legal d) : d.unrestricted ↔ d.lo ≤ d.rep.lower ∧ d.rep.upper ≤ d.hi := by
  cases d
  simp_all [Legal,IntDomain.unrestricted,IntDomain.full]
  omega

theorem limits (dom : ty.intDomain? = some d) (h : Legal d) (l : Requirements.IntegerLimit) :
    l.check ty = .ok () ↔ ∀ c ∈ claims d.rep l, Holds ty d c := by
  cases l <;> simp [Requirements.IntegerLimit.check,dom,claims,Holds,bind,Except.bind,pure,Except.pure,throw,throwThe,exact_bits h]
  case width => rfl
  case unrestricted =>
    split <;> rename_i width
    · simp_all
    cases complete : d.unrestricted <;> simp_all [←exact_bits h]
  case stored n =>
    split <;> simp_all [Legal, IntDomain.contains, IntDomain.full]
    omega

theorem Entails.preserves (rel : Entails old need) (dom : ty.intDomain? = some d) (h : Legal d)
    (prior : ∀ n ∈ old, n.applies need → n.limit.check ty = .ok ()) : need.limit.check ty = .ok () := by
  apply (limits dom h _).mpr
  intro c hit
  obtain ⟨n,hn,active,p,hp,imp⟩ := rel d.rep c hit
  exact retained imp ((limits dom h _).mp (prior n hn active) p hp)

end ViveProofs.Packages.Contracts.Integer
