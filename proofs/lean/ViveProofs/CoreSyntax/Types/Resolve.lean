-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import ViveProofs.CoreSyntax.Types.Expression

/-! Interpret a storage-type expression in a scope. The application
    rule supplies the resolved children in their written order to the
    scope's constructor lookup. That lookup handles bound parameters,
    builtins, host records and prepared alias templates. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core
open Header (bind_iff)

inductive Meaning (ctor : String → List Ty → Result Ty) : TypeExpr → Ty → Prop where
  | array (child : Meaning ctor t x) : Meaning ctor (.array n t) (.array n x)
  | integer : Meaning ctor (.integer d) (.ofIntDomain d)
  | packed (layout : TypeExpr.packed? name args = some fmt) : Meaning ctor (.app name args) (.packedBytes fmt.1 fmt.2)
  | app (ordinary : TypeExpr.packed? name args = none) (children : Each (Meaning ctor) args tys) (lookup : ctor name tys = .ok ty) :
      Meaning ctor (.app name args) ty

theorem resolveExpr_iff (scope : TypeScope) (expr : TypeExpr) :
    scope.resolveExpr bound expr = .ok ty ↔ Meaning (scope.resolveApp bound) expr ty := by
  cases expr with
  | integer d =>
    rw [TypeScope.resolveExpr]
    constructor <;> intro h <;> cases h
    · exact .integer
    · rfl
  | array n t =>
    rw [TypeScope.resolveExpr,bind_iff]
    constructor
    · rintro ⟨_,child,eq⟩
      cases eq
      exact .array ((resolveExpr_iff scope t).mp child)
    · intro h; cases h with | array child => exact ⟨_,(resolveExpr_iff scope t).mpr child,rfl⟩
  | app n ts =>
    rw [TypeScope.resolveExpr]
    constructor
    · cases h : TypeExpr.packed? n ts with
      | some fmt => intro hit; cases hit; exact .packed h
      | none =>
        intro hit
        obtain ⟨_,children,lookup⟩ := bind_iff.mp hit
        exact .app h (((each_iff _).mp children).imp (fun t _ _ ok => (resolveExpr_iff scope t).mp ok)) lookup
    · intro h
      cases h with
      | packed layout => rw [layout]; rfl
      | app ordinary children lookup =>
        rw [ordinary]
        exact bind_iff.mpr ⟨_,(each_iff _).mpr (children.imp (fun t _ _ ok => (resolveExpr_iff scope t).mpr ok)),lookup⟩
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem (a := t) (as := args) (by assumption); omega

def Denotes (scope : TypeScope) (params : List String) (source : String) (ty : Ty) :=
  ∃ tree, Form source tree ∧ Meaning (scope.resolveApp (params.map fun n => (n,.var n))) tree ty

theorem resolve_iff (scope : TypeScope) : scope.resolve params spelling = .ok ty ↔ Denotes scope params spelling ty := by
  simp only [TypeScope.resolve,bind_iff,read_iff,resolveExpr_iff,Denotes]

theorem resolves_iff (scope : TypeScope) : xs.mapM (scope.resolve ps) = .ok ts ↔ Each (Denotes scope ps) xs ts := by
  rw [Types.each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => (Types.resolve_iff _).mp e,
    fun h => h.imp fun _ _ _ e => (Types.resolve_iff _).mpr e⟩

theorem parseTy_iff : parseTy params spelling = .ok ty ↔ Denotes {} params spelling ty := resolve_iff {}

theorem range_iff (scope : TypeScope) (app : Application s "range" args) (full : args ≠ []) :
    scope.resolve params s = .ok ty ↔ ∃ d, Arithmetic.RangeAdmission args d ∧ ty = Ty.ofIntDomain d := by
  rw [resolve_iff]
  constructor
  · rintro ⟨_,term,meaning⟩
    cases term with
    | array a | arrayPrefix a => have := app.unique a; simp at this
    | named a kind => obtain ⟨rfl,rfl⟩ := app.unique a; exact (full (kind.2 rfl)).elim
    | range a ann =>
      cases meaning
      have eq := (app.unique a).2
      rw [eq]
      exact ⟨_,ann,rfl⟩
  · rintro ⟨_,rep,rfl⟩
    exact ⟨_,.range app rep,.integer⟩

/-- Once the declaring scope recognizes a protected constructor,
    its application ignores the consumer's same-named parameter. -/
theorem captured_application (scope : TypeScope) (bound : List (String × Ty))
    (fresh : bound.lookup key = none) (used : ¬bound.isEmpty)
    (marked : TypeExpr.nominalName? key = some name)
    (known : match scope with
      | ⟨aliases,records,hosts⟩ => (aliases.contains name || records.isSome || hosts.contains name) = true) :
    scope.resolveApp bound key args = scope.resolveApp [] name args := by
  have declared : scope.declaredName key = name := by
    rcases scope with ⟨aliases,records,hosts⟩
    simp only [TypeScope.declaredName,marked,known,↓reduceIte]
  simp [TypeScope.resolveApp,fresh,used,declared]

def Unshadowed (scope : TypeScope) (bound : List (String × Ty)) (name : String) : Prop :=
  match scope with | ⟨_,_,hosts⟩ => bound.lookup name = none ∧ ¬hosts.contains name

theorem prefix_lookup : TypeScope.resolveApp scope bound "array" [x] = .ok t ↔
    Unshadowed scope bound "array" ∧ ∃ n e, x = .array n e ∧ t = .arrayPrefix n e := by
  simp only [TypeScope.resolveApp, show scope.declaredName "array" = "array" by rfl,ite_self,
    show scope.packetInput? "array" [x] = none by rfl,
    show TypeExpr.builtinAtom "array" = none by rfl,beq_self_eq_true,↓reduceIte,pure_bind]
  rcases scope with ⟨aliases,rs,hosts⟩
  simp only [Unshadowed]
  cases bound.lookup "array" with
  | some _ => simp; intro bad; contradiction
  | none =>
    by_cases h : hosts.contains "array"
    · simp [h]; intro bad; contradiction
    simp only [h,not_false_eq_true,and_self,true_and,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i eq; cases eq; simp [eq_comm,and_assoc,pure,Except.pure]
    · rename_i none_
      constructor
      · intro bad; contradiction
      · rintro ⟨n,e,rfl,rfl⟩
        exact (none_ _ _ rfl).elim

theorem array_iff (scope : TypeScope) (app : Application s "array" args) :
    scope.resolve params s = .ok ty ↔
      (∃ elem size n t, args = [elem,size] ∧ Text.Natural size n ∧ 0 < n ∧
        scope.resolve params elem = .ok t ∧ ty = Ty.array n t) ∨
      (∃ elem n t, args = [elem,"prefix"] ∧ scope.resolve params elem = .ok (.array n t) ∧
        Unshadowed scope (params.map fun v => (v,.var v)) "array" ∧ ty = .arrayPrefix n t) := by
  rw [resolve_iff]
  constructor
  · rintro ⟨_,term,meaning⟩
    cases term with
    | range a => have := app.unique a; simp at this
    | named a kind => exact (kind.1 (app.unique a).1.symm).elim
    | array a count pos child =>
      cases meaning with
      | array t =>
        exact .inl ⟨_,_,_,_,(app.unique a).2,count,pos,(resolve_iff _).mpr ⟨_,child,t⟩,rfl⟩
    | arrayPrefix a child =>
      cases meaning with
      | packed bad => contradiction
      | app _ fields lookup =>
        cases fields with | cons item rest =>
          cases rest
          obtain ⟨clear,_,_,rfl,rfl⟩ := prefix_lookup.mp lookup
          exact .inr ⟨_,_,_,(app.unique a).2,(resolve_iff _).mpr ⟨_,child,item⟩,clear,rfl⟩
  · rintro (⟨_,_,_,_,rfl,count,pos,child,rfl⟩ | ⟨_,_,_,rfl,child,clear,rfl⟩)
    · obtain ⟨_,term,meaning⟩ := (resolve_iff _).mp child
      exact ⟨_,.array app count pos term,.array meaning⟩
    · obtain ⟨_,term,meaning⟩ := (resolve_iff _).mp child
      exact ⟨_,.arrayPrefix app term,.app rfl (.cons meaning .nil) (prefix_lookup.mpr ⟨clear,_,_,rfl,rfl⟩)⟩

end ViveProofs.CoreSyntax.Types
