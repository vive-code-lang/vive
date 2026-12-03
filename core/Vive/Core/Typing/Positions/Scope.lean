-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Roles

/-! The arity of a position’s dependency on its descriptors is
    invariant under storable substitutions. Variant fields retain a single descriptor. -/
namespace Vive.Core.Typing

variable {rs : List Record} {ps qs : List String} {args : List Ty} {bs : List (String × Ty)} {t : Ty}

private theorem Representation.instanceOf (ty : Representation rs ps (.named n args)) :
    ∃ r, findDecl? rs Record.name n = some r ∧ BindsTypes (findDecl? rs Record.name) r.params ps (r.params.zip args) := by
  rcases ty with bad | ⟨_,ok⟩
  · contradiction
  cases ok with
  | named found count _ _ _ elements => exact ⟨_,found,.zip count elements⟩

theorem namedRoot (found : findDecl? rs Record.name n = some r) :
    ((Ty.named n args).scopeRoot? rs).isSome = r.anchor.isSome := by
  change ((findDecl? rs Record.name n).bind _).isSome = _
  rw [found]
  change (r.anchor.bind _).isSome = _
  cases r.anchor <;> rfl

theorem namedRoots (found : findDecl? rs Record.name n = some r) :
    ((Ty.named n args).scopedRoots? rs).isSome ↔ r.anchor.isSome ∨ (r.pairRoots? rs args).isSome := by
  change ((findDecl? rs Record.name n).bind _).isSome ↔ _
  rw [found]
  dsimp only [Option.bind]
  cases r.pairRoots? rs args
  · simp only [Option.isSome_none,Bool.false_eq_true,or_false]
    change ((r.anchor.bind _).bind _).isSome ↔ _
    cases r.anchor <;> rfl
  simp

theorem Representation.scope (ty : Representation rs ps t) (nom : ∀ r ∈ rs, Nominal rs r)
    (flags : ∀ r ∈ rs, Anchors r) (bind_ : BindsTypes (findDecl? rs Record.name) ps qs bs) :
    ((t.subst bs).scopeRoot? rs).isSome = (t.scopeRoot? rs).isSome ∧
      ((t.subst bs).scopedRoots? rs).isSome = (t.scopedRoots? rs).isSome := by
  have given := ty.substitute bind_
  cases t <;> simp only [Ty.subst] at given ⊢ <;> try exact ⟨rfl,rfl⟩
  case var n =>
    obtain ⟨v,found,valid⟩ := bind_ _ ty.param
    simp only [found,Option.getD_some,valid.unscoped]
    refine ⟨?_,rfl⟩
    cases eq : v.scopeRoot? rs
    · rfl
    have yes := Anchors.single flags eq
    rw [valid.unscoped] at yes
    contradiction
  case named name ts =>
    obtain ⟨r,found,before⟩ := ty.instanceOf
    obtain ⟨r',new,after⟩ := given.instanceOf
    cases Option.some.inj (found.symm.trans new)
    have mem := List.mem_of_find?_eq_some (show rs.find? (·.name == name) = some r from by simpa [findDecl?] using found)
    refine ⟨by rw [namedRoot found,namedRoot found],Bool.eq_iff_iff.mpr ?_⟩
    rw [namedRoots found,namedRoots found,(nom _ mem).pairing flags before,(nom _ mem).pairing flags after]

  all_goals trivial

theorem Nominal.variantSingle {r : Record} {f : Field} (nom : ∀ r ∈ rs, Nominal rs r)
    (flags : ∀ r ∈ rs, Anchors r) (carrier : r ∈ rs) (variant : r.cases.isEmpty = false) (host : r.isHostView = false)
    (anchored : r.anchor.isSome) (field : f ∈ r.fields) (bind_ : BindsTypes (findDecl? rs Record.name) r.params qs bs)
    (scope_ : ((f.ty.subst bs).scopedRoots? rs).isSome) : ((f.ty.subst bs).scopeRoot? rs).isSome := by
  have shape := (nom r carrier).2.2.2 f field
  obtain ⟨one,all⟩ := shape.representation.scope nom flags bind_
  rw [all] at scope_
  rw [one]
  simp only [FieldType,host,anchored,variant,Bool.false_eq_true,↓reduceIte,Bool.true_and,Bool.not_false] at shape
  cases ty : f.ty <;> rw [ty] at scope_ shape <;> try contradiction
  all_goals
    simp only [Bool.false_eq_true,↓reduceIte] at shape
    rw [shape.2 ⟨trivial,trivial,scope_⟩]
    exact anchored

end Vive.Core.Typing
