-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Closure
import Vive.Core.Typing.Contracts
import Vive.Core.Check.Names
import Vive.Core.Result.Lists

/-! A permission accepted by the source requirement reader has a
    closed structural justification at every represented field type. -/
namespace Vive.Core.Requirements

open Analysis.Reachable
open Typing (Permit)

def Valid (rs : List Record) (k : Property) (t : Ty) := (k.parameters rs t).isSome = true

private theorem parameters_eq {k : Property} (kind : k ≠ .cObject) :
    k.parameters rs t = t.collectParams (k.step rs) := by
  cases k <;> first | rfl | contradiction

private theorem parameter (k : Property) : k.step rs (.var n) = some (.parameter n) := by
  cases k <;> rfl

private theorem children_iff (k : Property) : k.children rs t = some cs ↔ ParamStep.children (k.step rs) t = .ok cs := by
  rw [Property.children_eq,Result.toOption_ok]

/-- Every type variable inspected along a structural path is reported as
    a residual obligation of the original generic use. -/
theorem observed (read : d.parameters rs t = some params) (kind : d ≠ Property.cObject)
    (path : Typing.Component rs d t (.var n)) : n ∈ params := by
  have visit {u} (p : Typing.Component rs d t u) : Reach [t] (ParamStep.children (d.step rs)) u := by
    induction p with
    | here => exact .root List.mem_cons_self
    | child _ edge mem ih => exact .step ih ((children_iff d).mp edge) mem
  rw [parameters_eq kind] at read
  exact (Ty.collectParams_covers read (visit path)).2 n (by simp [ParamStep.parameters,parameter])

theorem Valid.extend (valid : Valid rs k t) (kind : k ≠ .cObject)
    (sub : ∀ u cs, k.children rs u = some cs → k.children ts u = some cs) : Valid ts k t := by
  unfold Valid at valid ⊢
  rw [parameters_eq kind,Ty.collectParams_iff] at valid ⊢
  obtain ⟨nodes,run⟩ := valid
  refine ⟨nodes,reachableFromRoots_transport run ?_⟩
  intro u _ cs hit
  exact (children_iff k).mp (sub u cs ((children_iff k).mpr hit))

theorem Valid.forget_extend (valid : Valid [] .forget t) : Valid rs .forget t := by
  apply valid.extend (by decide)
  intro u cs hit
  cases u <;> first | exact hit | contradiction

private theorem represented {rs : List Record} : Valid rs .cObject t ↔ ∃ obj, ObjectShape.ofType rs t = .ok obj := by
  unfold Valid Property.parameters
  cases h : ObjectShape.ofType rs t <;> simp [h,Except.toOption]

private theorem object {rs : List Record} (valid : Valid rs .cObject t) :
    ∃ cs, Property.cObject.children rs t = some cs ∧ ∀ u ∈ cs, Valid rs .cObject u := by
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
        simp only [Property.children_eq,ParamStep.children,Property.step,objectStep,findDecl?_eq,h]
        simp [declared,guard,Except.toOption]
      intro u mem
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,_,read_⟩ := Result.mapM_keeps all hf
      exact represented.mpr ⟨_,read_⟩
    simp only [repr_,if_false] at made
    contradiction

theorem Valid.children (h : Valid rs k t) : ∃ ts, k.children rs t = some ts ∧ ∀ u ∈ ts, Valid rs k u := by
  by_cases kind : k = .cObject
  · subst k; exact object h
  unfold Valid at *
  simp only [parameters_eq kind] at *
  obtain ⟨cs,read_,all⟩ := Ty.collectParams_step h
  exact ⟨cs,(children_iff k).mpr read_,all⟩

/-- Obtain one finite closed assignment for every permission validated
    by the compiler, including its recursive nominal fields. -/
theorem authorizes (admitted : Typing.Nominals.Admitted rs) (xs : List Permit) (checked_ : ∀ v ∈ xs, Valid rs v.1 v.2) :
    Typing.Contracts.Authorizes rs xs := by
  obtain ⟨_,_,rank,cap⟩ := admitted.ranks
  obtain ⟨domain,seeds,complete⟩ := Typing.Nominals.finite rank cap xs
  let permitted := Std.HashSet.ofList (domain.filter (fun v => (v.1.parameters rs v.2).isSome))
  have member (v) : v ∈ permitted ↔ v ∈ domain ∧ Valid rs v.1 v.2 := by
    simp [permitted,Valid,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  refine ⟨admitted,permitted,?_,fun v h => (member v).mpr ⟨seeds h,checked_ v h⟩⟩
  intro v mem
  obtain ⟨known,ok⟩ := (member v).mp (Std.HashSet.mem_toList.mp mem)
  obtain ⟨cs,read_,go⟩ := ok.children
  exact ⟨cs,read_,fun t h => (member _).mpr ⟨complete v known t (by rw [read_]; exact h),go _ h⟩⟩

theorem validates (closed : Typing.Closed rs ps) (used : (k,t) ∈ ps) (kind : k ≠ .cObject) : Valid rs k t := by
  unfold Valid
  rw [parameters_eq kind]
  apply Ty.collectParams_iff.mpr
  let known := (ps.toList.filter (fun use => use.1 == k)).map Prod.snd
  have member (t) : t ∈ known ↔ (k,t) ∈ ps := by
    simp [known,Std.HashSet.mem_toList]
  apply admits_iff_finite_solution.mpr
  refine ⟨known,by simp [member,used],fun u h => ?_⟩
  obtain ⟨cs,yes,all⟩ := closed _ (Std.HashSet.mem_toList.mpr ((member u).mp h))
  exact ⟨cs,(children_iff k).mp yes,fun t m => (member t).mpr (all t m)⟩

/-- Structural collection checks precisely the finite permission
    obligations. Object layout additionally constructs a finite tree. -/
theorem authorizes_iff (growth : Typing.Nominals.Admitted rs) (xs : List Permit) (kind : ∀ v ∈ xs, v.1 ≠ .cObject) :
    Typing.Contracts.Authorizes rs xs ↔ ∀ v ∈ xs, Valid rs v.1 v.2 := by
  constructor
  · rintro ⟨_,ps,closed,all⟩ v mem
    exact validates closed (all v mem) (kind v mem)
  · exact authorizes growth xs

end Vive.Core.Requirements
