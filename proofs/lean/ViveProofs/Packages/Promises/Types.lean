-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises.Types
import Vive.Core.Result.Lists
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.StructuralProof

/-! A replacement preserves integer limits and type permissions wherever
    the pinned default selections apply. -/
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

namespace ViveProofs.Packages.Contracts.Typed
open Vive.Core Vive.Compiler.Package.Promises
open Requirements (Property)

def Entails (old : List Need) : Need → Prop
  | .loan k gs => ∃ hs, .loan k hs ∈ old ∧ Need.applies hs gs
  | .limit n => Integer.Entails (old.filterMap Need.limit?) n
  | .property k t gs => ∃ p hs, .property p t hs ∈ old ∧ Need.provides p k ∧ hs ⊆ gs

private theorem covered_iff : Need.covered old need ↔ Entails old need := by
  cases need with
  | limit n => exact Integer.covered_iff
  | loan k gs =>
    simp only [Need.covered,List.any_eq_true,Entails]
    constructor
    · rintro ⟨a,ha,ok⟩
      cases a with
      | limit _ | property _ _ _ => contradiction
      | loan j hs =>
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        exact ⟨hs,ok.1 ▸ ha,ok.2⟩
    · rintro ⟨hs,m,ok⟩
      exact ⟨.loan k hs,m,by simp [ok]⟩
  | property k t gs =>
    simp only [Need.covered,List.any_eq_true,Entails]
    constructor
    · rintro ⟨a,ha,ok⟩
      cases a with
      | limit _ | loan _ _ => contradiction
      | property p u hs =>
        simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
        exact ⟨p,hs,ok.1.1 ▸ ha,ok.1.2,ok.2⟩
    · rintro ⟨p,hs,m,cover,scope⟩
      exact ⟨.property p t hs,m,by simpa [cover,List.all_eq_true] using scope⟩

theorem member (h : n ∈ old) : Entails old n := by
  cases n with
  | loan k gs => exact ⟨gs,h,by cases gs <;> simp [Need.applies,List.all_eq_true]⟩
  | limit n => exact Integer.member (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
  | property k t gs => exact ⟨k,gs,h,by simp [Need.provides],fun _ h => h⟩

theorem checked : Need.check old cur msg = .ok () ↔ ∀ n ∈ cur, Entails old n := by
  unfold Need.check
  rw [Result.forM_ok_iff]
  simp [Bool.or_eq_true,covered_iff,pure,Except.pure,throw,throwThe]
  exact ⟨fun h n hn => if hit : n ∈ old then member hit else h n hn hit, fun h n hn _ => h n hn⟩

private theorem provides_trans (a : Need.provides p q) (b : Need.provides q n) : Need.provides p n := by
  simp only [Need.provides,decide_eq_true_eq] at *
  rcases a with rfl | ⟨src,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact b
  all_goals simp_all
  rcases b with rfl|rfl <;> simp

/-- Each activated loan was already required under the same checks. -/
theorem Entails.activeLoan (h : Entails old (.loan k roles)) (hit : Need.applies roles checks) :
    ∃ scope, .loan k scope ∈ old ∧ Need.applies scope checks := by
  obtain ⟨scope,mem,pre⟩ := h
  refine ⟨scope,mem,?_⟩
  cases scope <;> cases roles <;> cases checks <;>
    simp [Need.applies,List.all_eq_true] at *
  exact fun _ r => hit _ (pre _ r)

theorem Entails.trans (a : ∀ n ∈ mid, Entails old n) (b : Entails mid need) : Entails old need := by
  cases need with
  | loan k gs =>
    obtain ⟨scope,hq,conds⟩ := b
    exact (a _ hq).activeLoan conds
  | limit n =>
    apply Integer.Entails.trans _ b
    intro q hit
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hit
    cases x <;> simp_all [Need.limit?,Entails]
    exact a _ hx
  | property k t gs =>
    obtain ⟨q,scope,hq,kind,conds⟩ := b
    obtain ⟨p,prior,hp,impl,pre⟩ := a _ hq
    exact ⟨p,prior,hp,provides_trans impl kind,fun _ h => conds (pre h)⟩

private theorem key_order {rs : List Record} {ty : Ty}
    (read_ : Property.parameters rs .key ty = some ps) :
    Property.parameters rs .order ty = some ps := by
  dsimp [Property.parameters] at read_ ⊢
  refine Ty.collectParams_transport (t := ty) (xs := ps) ?_ read_
  intro x v h
  cases x <;> try exact h
  case named name args =>
    dsimp only at h ⊢
    cases found : rs.find? (fun r => r.name == name) with
    | none => simp [found] at h
    | some r =>
      by_cases projection : r.hasOrderProjection
      · cases empty : r.cases.isEmpty <;> simp [found,projection,empty,guard,failure] at h
      · simpa [found,projection] using h

private theorem integer_key (read_ : Property.parameters rs .integer ty = some ps) :
    Property.parameters rs .key ty = some ps := by
  cases ty <;> simp [Property.parameters, Ty.collectParams, Ty.intDomain?] at read_
  all_goals subst ps; rfl

/-- A stronger property leaves the same unresolved parameters at substitution. -/
theorem property_preserved (rel : Need.provides p k)
    (accepted : Property.parameters rs p ty = some ps) :
    Property.parameters rs k ty = some ps := by
  simp only [Need.provides,decide_eq_true_eq] at rel
  rcases rel with rfl | ⟨src,dst⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact accepted
  · have numeric : Property.parameters rs .integer ty = some ps ∨ Property.parameters rs .floating ty = some ps :=
      src.elim (fun h => .inl (h ▸ accepted)) (fun h => .inr (h ▸ accepted))
    cases ty <;> simp [Property.parameters, Ty.collectParams, Ty.intDomain?] at numeric
    all_goals subst ps; rcases dst with rfl|rfl <;> rfl
  · exact integer_key accepted
  · exact key_order (integer_key accepted)
  · exact key_order accepted

/-- Selecting a default beyond the pinned set narrows the callers subject
    to a duty. Its carrier still admits the required operation. -/
theorem Entails.preserves (rel : Entails old (.property k ty guards)) (active : guards ⊆ selected)
    (prior : ∀ p hs, .property p ty hs ∈ old → hs ⊆ selected →
      Property.parameters rs p (ty.subst bs) = some []) :
    Property.parameters rs k (ty.subst bs) = some [] := by
  obtain ⟨p,hs,known,supplied,scope⟩ := rel
  exact property_preserved supplied (prior p hs known (fun _ h => active (scope h)))

end ViveProofs.Packages.Contracts.Typed
