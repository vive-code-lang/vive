-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Closure
import Vive.Core.Typing.Contracts
import Vive.Core.Check.Names
import Vive.Core.Result.Lists

/-! A permission accepted by the source requirement reader has a
    closed structural justification at every represented field type. -/
namespace Vive.Core

open Analysis.Reachable

def Typing.Duty.property : Typing.Duty → Requirements.Property
  | .copy => .duplicate
  | .forget => .forget
  | .dispose => .dispose
  | .key => .key
  | .order => .order
  | .object => .cObject
  | .integer => .integer
  | .floating => .floating
  | .mobile => .mobile
  | .share => .sharedElement

namespace Requirements

open Typing (Duty Permit)

def Valid (rs : List Record) (k : Duty) (t : Ty) := (k.property.parameters rs t).isSome = true

private def Implements (rs : List Record) (k : Duty) :=
  ∃ step, (∀ t, k.property.parameters rs t = Ty.collectParams step t) ∧
    (∀ n, step (.var n) = some (.parameter n)) ∧
    ∀ t cs, ParamStep.children step t = .ok cs ↔ k.children rs t = some cs

private abbrev visible (row : Option ParamStep) := (ParamStep.expand row).toOption

private theorem when_ (P : Prop) [Decidable P] (f : Unit → Option α) :
    (guard P : Option Unit).bind f = if P then f () else none := by
  by_cases h : P <;> simp [guard,h,failure]

private theorem visible_if (p : Prop) [Decidable p] (a b) :
    visible (if p then a else b) = if p then visible a else visible b := apply_ite ..

private theorem some_if (p : Prop) [Decidable p] (x : α) : (if p then some x else none).isSome ↔ p := by
  by_cases h : p <;> simp [h]

private theorem implemented (k : Duty) (kind : k ≠ .object) (rs) : Implements rs k := by
  have agree (r : Result (List Ty)) (o : Option (List Ty)) (same : r.toOption = o) :
      ∀ cs, r = .ok cs ↔ o = some cs := by cases same; cases r <;> simp [Except.toOption]
  unfold Implements
  cases k <;> first | contradiction | skip
  all_goals simp only [Duty.property,Property.parameters,Ty.useParams,ValueUse.step,Ty.dropParams,
    show (ValueUse.duplicate == .share) = false from rfl,show (ValueUse.forget == .share) = false from rfl,
    show (ValueUse.share == .share) = true from rfl,Bool.false_eq_true,↓reduceIte]
  all_goals refine ⟨_,fun _ => rfl, fun _ => rfl,?_⟩
  all_goals intro t; refine agree _ _ ?_; cases t <;> try rfl
  all_goals rename_i n args
  all_goals cases h : rs.find? (·.name == n)
  all_goals unfold ParamStep.children
  all_goals change _ = (findDecl? rs Record.name n >>= _)
  all_goals simp only [ParamStep.value,Ty.dropStep,Ty.dropStepWith,ThreadAccess.step,ThreadAccess.stepWith,findDecl?_eq,h,bind,when_,visible_if]
  all_goals simp [when_,visible_if,some_if,Record.isScoped,h,and_assoc]
  all_goals simp [visible,ParamStep.expand,Except.toOption,Ty.intDomain?]
  case dispose.named.some r => cases r.isResource <;> cases r.hostBinding <;> rfl
  all_goals split <;> simp_all

/-- Every type variable inspected along a structural path is reported as
    a residual obligation of the original generic use. -/
theorem observed (read : d.property.parameters rs t = some params) (kind : d ≠ Duty.object)
    (path : Typing.Component rs d t (.var n)) : n ∈ params := by
  obtain ⟨step,same,vars,children⟩ := implemented d kind rs
  have visit {u} (p : Typing.Component rs d t u) : Reach [t] (ParamStep.children step) u := by
    induction p with
    | here => exact .root List.mem_cons_self
    | child _ edge mem ih => exact .step ih ((children _ _).mpr edge) mem
  rw [same] at read
  exact (Ty.collectParams_covers read (visit path)).2 n (by simp [ParamStep.parameters,vars])

theorem Valid.extend (valid : Valid rs k t) (kind : k ≠ .object)
    (sub : ∀ u cs, k.children rs u = some cs → k.children ts u = some cs) : Valid ts k t := by
  obtain ⟨a,old,_,read⟩ := implemented k kind rs
  obtain ⟨b,target,_,fetch⟩ := implemented k kind ts
  unfold Valid at valid ⊢
  rw [old,Ty.collectParams_iff] at valid
  rw [target,Ty.collectParams_iff]
  obtain ⟨nodes,run⟩ := valid
  refine ⟨nodes,reachableFromRoots_transport run ?_⟩
  intro u _ cs hit
  exact (fetch u cs).mpr (sub u cs ((read u cs).mp hit))

theorem Valid.forget_extend (valid : Valid [] .forget t) : Valid rs .forget t := by
  apply valid.extend (by decide)
  intro u cs hit
  cases u <;> first | exact hit | contradiction

private theorem represented {rs : List Record} : Valid rs .object t ↔ ∃ obj, ObjectShape.ofType rs t = .ok obj := by
  unfold Valid Duty.property Property.parameters
  cases h : ObjectShape.ofType rs t <;> simp [h,Except.toOption]

private theorem object {rs : List Record} (valid : Valid rs .object t) :
    ∃ cs, Duty.object.children rs t = some cs ∧ ∀ u ∈ cs, Valid rs .object u := by
  obtain ⟨shape,made⟩ := represented.mp valid
  rw [ObjectShape.ofType.eq_def] at made
  cases t <;> simp only [Ty.isScalar,Bool.false_eq_true,↓reduceIte,pure_bind] at made
  all_goals first | contradiction | exact ⟨[],rfl,by simp⟩ | skip
  case array n elem =>
    obtain ⟨obj,read_,_⟩ := Result.bind_ok made
    exact ⟨[elem],rfl,by simpa using represented.mpr ⟨obj,read_⟩⟩
  case named n ts =>
    cases h : rs.find? (·.name == n) <;> simp only [h] at made
    · contradiction
    rename_i r
    by_cases repr_ : r.isCProduct
    · simp only [repr_,if_true,pure_bind] at made
      obtain ⟨_,all,_⟩ := Result.bind_ok made
      refine ⟨(r.fieldsAt ts).map Field.ty,?_,?_⟩
      · have declared : r.reprC := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp repr_).1).1
        change (findDecl? rs Record.name n >>= _) = _
        simp [findDecl?_eq,h,declared,guard]
      intro u mem
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,_,read_⟩ := Result.mapM_keeps all hf
      exact represented.mpr ⟨_,read_⟩
    simp only [repr_,if_false] at made
    contradiction

theorem Valid.children (h : Valid rs k t) : ∃ ts, k.children rs t = some ts ∧ ∀ u ∈ ts, Valid rs k u := by
  by_cases kind : k = .object
  · subst k; exact object h
  obtain ⟨step,same,_,children⟩ := implemented k kind rs
  unfold Valid at *
  simp only [same] at *
  obtain ⟨cs,read_,all⟩ := Ty.collectParams_step h
  exact ⟨cs,(children _ _).mp read_,all⟩

/-- Obtain one finite closed assignment for every permission validated
    by the compiler, including its recursive nominal fields. -/
theorem authorizes (admitted : Typing.Nominals.Admitted rs) (xs : List Permit) (checked_ : ∀ v ∈ xs, Valid rs v.1 v.2) :
    Typing.Contracts.Authorizes rs xs := by
  obtain ⟨_,_,rank,cap⟩ := admitted.ranks
  obtain ⟨domain,seeds,complete⟩ := Typing.Nominals.finite rank cap xs
  let permitted := Std.HashSet.ofList (domain.filter (fun v => (v.1.property.parameters rs v.2).isSome))
  have member (v) : v ∈ permitted ↔ v ∈ domain ∧ Valid rs v.1 v.2 := by
    simp [permitted,Valid,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  refine ⟨admitted,permitted,?_,fun v h => (member v).mpr ⟨seeds h,checked_ v h⟩⟩
  intro v mem
  obtain ⟨known,ok⟩ := (member v).mp (Std.HashSet.mem_toList.mp mem)
  obtain ⟨cs,read_,go⟩ := ok.children
  exact ⟨cs,read_,fun t h => (member _).mpr ⟨complete v known t (by rw [read_]; exact h),go _ h⟩⟩

theorem validates (closed : Typing.Closed rs ps) (used : (k,t) ∈ ps) (kind : k ≠ .object) : Valid rs k t := by
  obtain ⟨step,same,_,children⟩ := implemented k kind rs
  unfold Valid
  rw [same]
  apply Ty.collectParams_iff.mpr
  let known := (ps.toList.filter (fun use => use.1 == k)).map Prod.snd
  have member (t) : t ∈ known ↔ (k,t) ∈ ps := by
    simp [known,Std.HashSet.mem_toList]
  apply admits_iff_finite_solution.mpr
  refine ⟨known,by simp [member,used],fun u h => ?_⟩
  obtain ⟨cs,yes,all⟩ := closed _ (Std.HashSet.mem_toList.mpr ((member u).mp h))
  exact ⟨cs,(children _ _).mpr yes,fun t m => (member t).mpr (all t m)⟩

/-- Structural collection checks precisely the finite permission
    obligations. Object layout additionally constructs a finite tree. -/
theorem authorizes_iff (growth : Typing.Nominals.Admitted rs) (xs : List Permit) (kind : ∀ v ∈ xs, v.1 ≠ .object) :
    Typing.Contracts.Authorizes rs xs ↔ ∀ v ∈ xs, Valid rs v.1 v.2 := by
  constructor
  · rintro ⟨_,ps,closed,all⟩ v mem
    exact validates closed (all v mem) (kind v mem)
  · exact authorizes growth xs

end Requirements
end Vive.Core
