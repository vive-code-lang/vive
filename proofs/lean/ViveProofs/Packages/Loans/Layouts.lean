-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loans.Arguments
import ViveProofs.Packages.Records.Bounds
import Vive.Core.Check.Signatures

/-! Recover the storage and scope facts from successful Core checking. -/
namespace ViveProofs.Packages.Loans
open Vive.Core Storage Typing

/-- A borrowed field also has a well-formed element. -/
private def ValidType (rs : List Record) (ps : List String) (t : Ty) :=
  Representation rs ps t ∧ ∀ u, t.inner? = some u →
    u = .bytes ∨ Formed (findDecl? rs Record.name) ps false u

private theorem formed (h : Formed (findDecl? rs Record.name) ps b t) : ValidType rs ps t := by
  refine ⟨.inr ⟨_,h⟩,?_⟩
  intro u edge
  cases h <;> simp only [Ty.inner?,reduceCtorEq,Option.some.injEq] at edge
  all_goals subst u; right; assumption

private theorem slot (h : SlotType rs ps t) : ValidType rs ps t := by
  refine ⟨h.representation,?_⟩
  intro u edge
  cases t <;> simp only [Ty.inner?,reduceCtorEq,Option.some.injEq] at edge
  all_goals subst u
  case slice elem =>
    cases elem <;> first | exact Or.inl rfl | exact Or.inr h
  all_goals first | exact Or.inr h | exact (formed h).2 _ rfl

private theorem field (h : FieldType rs r f) : ValidType rs r.params f.ty := by
  simp only [FieldType] at h
  repeat' first | exact slot h.2 | exact slot h | exact formed h.1 | split at h

private theorem inner_subst (nonvar : ∀ n, t ≠ Ty.var n) :
    (t.subst bs).inner? = t.inner?.map (·.subst bs) := by
  cases t <;> simp [Ty.subst,Ty.inner?]
  exact (nonvar _ rfl).elim

private theorem substitute (h : ValidType rs ps t)
    (bound : BindsTypes (findDecl? rs Record.name) ps qs bs) : ValidType rs qs (t.subst bs) := by
  by_cases variable_ : ∃ n, t = .var n
  · obtain ⟨n,rfl⟩ := variable_
    obtain ⟨_,hit,ok⟩ := bound n h.1.variable
    simpa [Ty.subst,hit] using formed ok
  refine ⟨h.1.substitute bound,?_⟩
  intro u edge
  rw [inner_subst (by simpa using variable_),Option.map_eq_some'] at edge
  obtain ⟨v,inner,rfl⟩ := edge
  rcases h.2 v inner with rfl | value
  · left; simp [Ty.subst]
  · exact .inr ((value.substitute bound).elim id id)

private theorem lookup (ok : Records.Valid rs) :
    (Record.byName rs)[n]? = findDecl? rs Record.name n := by
  simp [Record.byName,Vive.Analysis.toMap,indexed_findDecl? ok.distinct,findDecl?,List.findM?_id]

private theorem other (plain : ¬∃ n args, t = Ty.named n args) :
    children rs t = .ok t.inner?.toList := by
  cases t <;> try rfl
  exact (plain ⟨_,_,rfl⟩).elim

private theorem stored_valid (ok : Records.Valid rs) (nom : ∀ r ∈ rs, Nominal rs r)
    (initial : ValidType rs ps root) (path : Stored rs [root] t) : ValidType rs ps t := by
  induction path with
  | root hit => rwa [List.mem_singleton.mp hit]
  | @step parent types child _ call hit ih =>
    by_cases product : ∃ n args, parent = .named n args
    · obtain ⟨n,args,rfl⟩ := product
      obtain ⟨r,found,size,formed_⟩ := ih.1.nominal
      simp [children,lookup ok,found,pure,Except.pure] at call
      rw [← call,Record.fieldsAt,List.map_map] at hit
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hit
      have source := (nom r (findDecl?_member found).1).2.2.2 f hf
      exact substitute (field source) (.zip size formed_)
    rw [other product] at call
    rw [← Except.ok.inj call] at hit
    have edge : parent.inner? = some child := by simpa using hit
    rcases ih.2 child edge with rfl | value
    · exact slot True.intro
    · exact formed value

private theorem authorized (ok : Records.Valid rs) (nom : ∀ r ∈ rs, Nominal rs r)
    {d : Proc} {args : List Ty} (value : Formed (findDecl? rs Record.name) d.params b t)
    (count : args.length = d.params.length)
    (numeric : ∀ n, ScalarInputs.scalarType d (.var n) → ((Ty.var n).subst (d.params.zip args)).isScalar) :
    Substitution rs d args t := by
  have each {u} (seen : Stored rs [t] u) := (stored_valid ok nom (formed value) seen).1
  refine ⟨Records.stored_types ok _,?_,count,fun _ h => (each h).variable,numeric⟩
  intro name params r seen key
  obtain ⟨layout,found,arity,_⟩ := (each seen).nominal
  rw [lookup ok,found] at key
  cases Option.some.inj key
  exact ⟨(nom _ (findDecl?_member found).1).2.2.2,arity⟩

/-- Successful checking supplies the layout and name facts for a formed
    target. Substitution needs matching arity and scalar numeric arguments. -/
theorem Substitution.ofChecked (checked : Vive.Core.check source_ = .ok p)
    {d : Proc} {args : List Ty} (value : Formed (findDecl? p.records Record.name) d.params b t)
    (count : args.length = d.params.length)
    (numeric : ∀ n, ScalarInputs.scalarType d (.var n) → ((Ty.var n).subst (d.params.zip args)).isScalar) :
    Substitution p.records d args t :=
  authorized (Records.checked checked) (check_nominal_types checked) value count numeric

theorem Substitution.ofRechecked {img : KeyLower.ConcreteImage} (rechecked : img.recheck = .ok p)
    {d : Proc} {args : List Ty} (value : Formed (findDecl? p.records Record.name) d.params b t)
    (count : args.length = d.params.length)
    (numeric : ∀ n, ScalarInputs.scalarType d (.var n) → ((Ty.var n).subst (d.params.zip args)).isScalar) :
    Substitution p.records d args t :=
  authorized (Records.rechecked rechecked) (img.recheck_nominal_types rechecked) value count numeric

end ViveProofs.Packages.Loans
