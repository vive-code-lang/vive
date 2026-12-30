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

/-- Scalars are destination-free. An active loan of a fixed destination
    permits no assignment of type arguments. -/
structure AllowedLoans (old : List Need) (checks : Option (List ReadTrigger)) (plain : Nat → Prop) : Prop where
  scalar : ∀ i, Need.applies (some [.scalar i]) checks → plain i
  storage : ∀ i, Need.applies (some [.storage i]) checks → ¬plain i
  required : ∀ k scope, .loan k scope ∈ old → Need.applies scope checks → k.elim False plain

def Entails (old : List Need) : Need → Prop
  | .loan k gs => ∀ checks plain, AllowedLoans old checks plain → Need.applies gs checks → k.elim False plain
  | .limit n => Integer.Entails (old.filterMap Need.limit?) n
  | .property k t gs => ∃ p hs, .property p t hs ∈ old ∧ Need.provides p k ∧ hs ⊆ gs
  | .binding call gs => ∃ prior hs, .binding prior hs ∈ old ∧
      Need.bindingCovered prior hs call gs

private theorem applies_trans (pre : Need.applies scope roles) (hit : Need.applies roles checks) :
    Need.applies scope checks := by
  cases scope <;> cases roles <;> cases checks <;>
    simp [Need.applies,List.all_eq_true] at *
  exact fun _ r => hit _ (pre _ r)

private theorem applies_refl : Need.applies gs gs := by cases gs <;> simp [Need.applies,List.all_eq_true]

/-- Permitted checks require the same loan unless its own scalar condition discharges it. -/
theorem Entails.activeLoan (h : Entails old (.loan k roles)) (hit : Need.applies roles checks)
    (valid : AllowedLoans old checks plain) :
    k.any (fun i => Need.applies (some [.scalar i]) roles) ∨
      ∃ scope, .loan k scope ∈ old ∧ Need.applies scope checks := by
  let requested := fun i => Need.applies (some [.scalar i]) roles ∨
    ∃ scope, .loan (some i) scope ∈ old ∧ Need.applies scope checks
  have grant : AllowedLoans old roles requested := by
    refine ⟨fun _ h => .inl h,?_,?_⟩
    · rintro i uses (scalar | ⟨scope,mem,active⟩)
      · exact valid.storage i (applies_trans uses hit) (valid.scalar i (applies_trans scalar hit))
      · exact valid.storage i (applies_trans uses hit) (valid.required _ _ mem active)
    intro j scope mem pre
    have active := applies_trans pre hit
    cases j with
    | none => exact valid.required _ _ mem active
    | some i => exact .inr ⟨scope,mem,active⟩
  have prior := h roles requested grant applies_refl
  cases k with
  | none => exact False.elim prior
  | some i => exact prior

private theorem condition : r ∈ gs.getD [] ↔ Need.applies (some [r]) gs := by
  cases gs <;> simp [Need.applies]

private theorem covered_iff : Need.covered old need ↔ Entails old need := by
  cases need with
  | limit n => exact Integer.covered_iff
  | loan k gs =>
    simp only [Need.covered,Bool.or_eq_true,List.any_eq_true]
    rw [or_comm]
    constructor
    · intro grant checks plain valid hit
      have enough (i) (free : plain i) (cover : some i == k || Need.applies (some [.storage i]) gs) :
          k.elim False plain := by
        simp only [Bool.or_eq_true,beq_iff_eq] at cover
        rcases cover with rfl | use
        · exact free
        · exact False.elim (valid.storage i (applies_trans use hit) free)
      rcases grant with ⟨r,mem,cover⟩ | ⟨n,mem,cover⟩
      · cases r with
        | input _ | storage _ => contradiction
        | scalar i => exact enough i (valid.scalar i (applies_trans (condition.mp mem) hit)) cover
      cases n with
      | limit _ | property _ _ _ | binding _ _ => contradiction
      | loan j hs =>
        obtain ⟨pre,args⟩ := Bool.and_eq_true_iff.mp cover
        have free := valid.required _ _ mem (applies_trans pre hit)
        cases j with
        | none => exact False.elim free
        | some i => exact enough i free args
    · intro h
      apply Classical.byContradiction
      intro denied
      have grant : AllowedLoans old gs (fun i => ¬Need.applies (some [.storage i]) gs) := by
        refine ⟨?_,fun _ hit free => free hit,?_⟩
        · intro i scalar stores
          exact denied (.inl ⟨.scalar i,condition.mpr scalar,by simp [stores]⟩)
        · intro j scope mem active
          cases j with
          | none => exact denied (.inr ⟨_,mem,by simp [active]⟩)
          | some i =>
            intro stores
            exact denied (.inr ⟨_,mem,by simp [stores,active]⟩)
      rcases h.activeLoan applies_refl grant with auto | ⟨hs,m,pre⟩
      · cases k with
        | none => contradiction
        | some i => exact denied (.inl ⟨.scalar i,condition.mpr auto,by simp⟩)
      · exact denied (.inr ⟨_,m,by cases k <;> simp [pre]⟩)
  | binding call gs =>
    simp only [Need.covered,List.any_eq_true,Entails]
    constructor
    · rintro ⟨a,ha,ok⟩
      cases a with
      | limit _ | loan _ _ | property _ _ _ => contradiction
      | binding prior hs => exact ⟨prior,hs,ha,ok⟩
    · rintro ⟨prior,hs,m,cover⟩
      exact ⟨.binding prior hs,m,cover⟩
  | property k t gs =>
    simp only [Need.covered,List.any_eq_true,Entails]
    constructor
    · rintro ⟨a,ha,ok⟩
      cases a with
      | limit _ | loan _ _ | binding _ _ => contradiction
      | property p u hs =>
        simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
        exact ⟨p,hs,ok.1.1 ▸ ha,ok.1.2,ok.2⟩
    · rintro ⟨p,hs,m,cover,scope⟩
      exact ⟨.property p t hs,m,by simpa [cover,List.all_eq_true] using scope⟩

theorem member (h : n ∈ old) : Entails old n := by
  cases n with
  | loan k gs => exact fun _ _ valid hit => valid.required k gs h hit
  | limit n => exact Integer.member (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
  | property k t gs => exact ⟨k,gs,h,by simp [Need.provides],fun _ h => h⟩
  | binding call gs => exact ⟨call,gs,h,by simp [Need.bindingCovered]⟩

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

private theorem resolved_agrees (fixed actual : TypeBindings.Env)
    (h : ∀ p ∈ fixed, Need.retained actual p) :
    ∀ n v, (Need.resolved fixed).lookup n = some v →
      v.subst actual = (Ty.var n).subst actual := by
  induction fixed with
  | nil => simp [Need.resolved]
  | cons pair rest ih =>
    obtain ⟨k,t⟩ := pair
    have tail := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    intro n v hit
    by_cases eq : n = k
    · subst n
      simp [Need.resolved] at hit
      subst v
      rw [Ty.subst_fixed_args t _ actual tail]
      simpa [Need.retained] using h (k,t) (by simp)
    · have miss : (n == k) = false := by simp [eq]
      apply tail n v
      simpa [Need.resolved,List.lookup,miss] using hit

private theorem call_fixed (q : ProcInstance) (fixed actual : TypeBindings.Env)
    (h : ∀ p ∈ fixed, Need.retained actual p) :
    (q.subst (Need.resolved fixed)).subst actual = q.subst actual := by
  simp [ProcInstance.subst,ProcInstance.ofCall,TypeBindings.substTuple,List.map_map,
    Function.comp_def,Ty.subst_fixed_args _ _ actual (resolved_agrees fixed actual h)]

private theorem views_trans {a b c : Need.BindingView} (pre : a.covers b p q)
    (post : b.covers c q r) : a.covers c p r := by
  simp only [Need.BindingView.covers,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.mem_map,beq_iff_eq] at *
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨h,hh,eq⟩ := pre.1.1 g hg
    obtain ⟨k,hk,match_⟩ := post.1.1 h hh
    have step := congrArg (fun u => ProcInstance.subst u (Need.resolved c.equations)) eq
    simp only [call_fixed _ _ _ post.1.2] at step
    exact ⟨k,hk,match_.trans step⟩
  · rintro ⟨n,t⟩ mem
    have eq := pre.1.2 (n,t) mem
    simp only [Need.retained,beq_iff_eq] at eq ⊢
    have step := congrArg (fun u => Ty.subst u (Need.resolved c.equations)) eq
    simpa only [Ty.subst_fixed_args _ _ _ (resolved_agrees _ _ post.1.2)] using step
  · have step := congrArg (fun u => ProcInstance.subst u (Need.resolved c.equations)) pre.2
    simp only [call_fixed _ _ _ post.1.2] at step
    exact step.trans post.2

private theorem bindings_trans (pre : Need.bindingCovered p hs q gs)
    (post : Need.bindingCovered q gs r ks) : Need.bindingCovered p hs r ks := by
  have view {v : Option Need.BindingView} {f : Need.BindingView → Bool} :
      v.any f ↔ ∃ a, v = some a ∧ f a := by cases v <;> simp
  simp only [Need.bindingCovered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,view] at *
  rcases pre with ⟨rfl,rfl⟩ | ⟨a,ha,b,hb,ab⟩
  · exact post
  rcases post with ⟨rfl,rfl⟩ | ⟨b',hb',c,hc,bc⟩
  · exact .inr ⟨a,ha,b,hb,ab⟩
  have eq := Option.some.inj (hb.symm.trans hb')
  subst b'
  exact .inr ⟨a,ha,c,hc,views_trans ab bc⟩

theorem Entails.trans (a : ∀ n ∈ mid, Entails old n) (b : Entails mid need) : Entails old need := by
  cases need with
  | loan k gs =>
    intro checks plain valid active
    apply b checks plain _ active
    exact ⟨valid.scalar,valid.storage,fun j scope mem hit => a _ mem checks plain valid hit⟩
  | limit n =>
    apply Integer.Entails.trans _ b
    intro q hit
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hit
    cases x <;> simp_all [Need.limit?,Entails]
    exact a _ hx
  | binding call gs =>
    obtain ⟨q,scope,hq,cover⟩ := b
    obtain ⟨p,prior,hp,pre⟩ := a _ hq
    exact ⟨p,prior,hp,bindings_trans pre cover⟩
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
    dsimp only [Property.step,Requirements.keyStep] at h ⊢
    cases found : findDecl? rs Record.name name with
    | none => simp [found] at h
    | some r =>
      by_cases projection : r.hasOrderProjection
      · cases empty : r.cases.isEmpty <;> simp [found,projection,empty,guard,failure] at h
      · simpa [found,projection] using h

private theorem integer_key (read_ : Property.parameters rs .integer ty = some ps) :
    Property.parameters rs .key ty = some ps := by
  cases ty <;> simp [Property.parameters, Property.step, Ty.collectParams, Ty.intDomain?] at read_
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
    cases ty <;> simp [Property.parameters, Property.step, Ty.collectParams, Ty.intDomain?] at numeric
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
