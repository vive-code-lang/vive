-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Anchors

/-! A paired position selects fields with immutable anchors. Substituting
    storable type arguments preserves each role, including its access mode. -/
namespace Vive.Core.Typing

variable {rs : List Record} {ps qs : List String} {args : List Ty} {bs : List (String × Ty)} {t : Ty}

def MemberRole (rs : List Record) (t : Ty) :=
  ∃ root, t.scopeRoot? rs = some root ∧ root.byteCarrier ≠ .mutbytes

private theorem looked {args : List Ty} {keys : List String} (found : (keys.zip args).lookup n = some t) : t ∈ args := by
  induction keys generalizing args with
  | nil => contradiction
  | cons key ks ih =>
    cases args with
    | nil => contradiction
    | cons x xs =>
      cases hit : n == key <;> simp [List.lookup,hit] at found
      · exact .tail _ (ih found)
      simp [found]

private theorem mutable_subst {keys : List String} (types : ∀ x ∈ args, Formed (findDecl? rs Record.name) ps false x) :
    (t.subst (keys.zip args)).byteCarrier = .mutbytes ↔ t.byteCarrier = .mutbytes := by
  cases t <;> simp only [Ty.subst] <;> try simp [Ty.byteCarrier]
  rename_i n
  cases x : (keys.zip args).lookup n
  · simp
  have h := (types _ (looked x)).noLoan
  rename_i a
  cases a <;> first | contradiction | simp [Ty.byteCarrier]

theorem loan_subst {keys : List String} (types : ∀ x ∈ args, Formed (findDecl? rs Record.name) ps false x) :
    (t.subst (keys.zip args)).isLoan = t.isLoan := by
  cases t <;> simp only [Ty.subst] <;> try rfl
  case var n =>
    cases hit : (keys.zip args).lookup n
    · rfl
    exact (types _ (looked hit)).noLoan
  all_goals trivial

private def DeclaredRole (rs : List Record) (n : String) :=
  ∃ r, findDecl? rs Record.name n = some r ∧ ∃ a, r.anchor = some a ∧ a.byteCarrier ≠ .mutbytes

private theorem named (types : ∀ x ∈ args, Formed (findDecl? rs Record.name) ps false x) :
    MemberRole rs (.named n args) ↔ DeclaredRole rs n := by
  unfold MemberRole DeclaredRole
  change (∃ root, ((findDecl? rs Record.name n).bind fun r => r.anchor.bind fun a =>
    some (a.subst (r.params.zip args))) = some root ∧ root.byteCarrier ≠ .mutbytes) ↔ _
  simp only [Option.bind_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨root,⟨r,mem,a,source,rfl⟩,allowed⟩
    exact ⟨r,mem,a,source,fun eq => allowed ((mutable_subst types).mpr eq)⟩
  rintro ⟨r,mem,a,source,allowed⟩
  exact ⟨_,⟨r,mem,a,source,rfl⟩,fun eq => allowed ((mutable_subst types).mp eq)⟩

theorem Representation.param (ty : Representation rs ps (.var n)) : n ∈ ps := by
  rcases ty with bad | ⟨_,ok⟩
  · contradiction
  cases ok; assumption

theorem Representation.arguments (ty : Representation rs ps (.named n args)) :
    ∀ x ∈ args, Formed (findDecl? rs Record.name) ps false x := by
  rcases ty with bad | ⟨_,ok⟩
  · contradiction
  cases ok; assumption

theorem Representation.memberRole (ty : Representation rs ps t)
    (bind_ : BindsTypes (findDecl? rs Record.name) ps qs bs) :
    MemberRole rs (t.subst bs) ↔ MemberRole rs t := by
  have given := ty.substitute bind_
  cases t <;> simp only [Ty.subst] at given ⊢
  case named => rw [named given.arguments,named ty.arguments]
  case var n =>
    obtain ⟨v,found,valid⟩ := bind_ _ ty.param
    simp only [found,Option.getD_some]
    constructor
    · rintro ⟨root,exists_,_⟩
      rw [valid.unanchored] at exists_
      contradiction
    rintro ⟨_,bad,_⟩; contradiction
  all_goals first | rfl | simp [MemberRole,Ty.scopeRoot?,ScopedRecords.root?,Ty.byteCarrier]


private theorem bounds {r : Record} (chosen : r.pairIndices? = some (i,j)) :
    i < r.fields.length ∧ j < r.fields.length := by
  simp [Record.pairIndices?,Option.bind_eq_some] at chosen
  obtain ⟨a,b,_,_,left,right⟩ := chosen
  obtain ⟨hi,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp left
  obtain ⟨hj,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp right
  exact ⟨hi,hj⟩

def PairRoles (rs : List Record) :=
  ∀ r ∈ rs, r.pairedFields.isSome → (r.pairRoots? rs (r.params.map Ty.var)).isSome

def DeclaredPair (rs : List Record) (r : Record) :=
  ∃ i j, r.pairIndices? = some (i,j) ∧ MemberRole rs r.fields[i]!.ty ∧ MemberRole rs r.fields[j]!.ty

private theorem pair_roles {r : Record} : (r.pairRoots? rs args).isSome ↔
    ∃ i j, r.pairIndices? = some (i,j) ∧ MemberRole rs (r.fieldsAt args)[i]!.ty ∧ MemberRole rs (r.fieldsAt args)[j]!.ty := by
  simp [Record.pairRoots?,ScopedRecords.pair?,Option.isSome_iff_exists,Option.bind_eq_some,MemberRole,guard]
  constructor
  · rintro ⟨_,_,i,j,idx,x,l,y,r,⟨ok,safe⟩,_⟩
    exact ⟨i,j,idx,⟨x,l,ok⟩,y,r,safe⟩
  rintro ⟨i,j,idx,⟨x,l,ok⟩,y,r,safe⟩
  exact ⟨x,y,i,j,idx,x,l,y,r,⟨ok,safe⟩,rfl,rfl⟩

theorem Nominal.pairRoles {r : Record} (nom : Nominal rs r)
    (bind_ : BindsTypes (findDecl? rs Record.name) r.params ps (r.params.zip args)) :
    (r.pairRoots? rs args).isSome ↔ DeclaredPair rs r := by
  have role {i} (bound : i < r.fields.length) : MemberRole rs (r.fieldsAt args)[i]!.ty ↔ MemberRole rs r.fields[i]!.ty := by
    have field := (nom.2.2.2 r.fields[i] (List.getElem_mem bound)).representation
    simpa [Record.fieldsAt,bound] using field.memberRole bind_
  rw [pair_roles]
  constructor
  · rintro ⟨i,j,selected,left,right⟩
    obtain ⟨here,there⟩ := bounds selected
    exact ⟨i,j,selected,(role here).mp left,(role there).mp right⟩
  rintro ⟨i,j,selected,left,right⟩
  obtain ⟨here,there⟩ := bounds selected
  exact ⟨i,j,selected,(role here).mpr left,(role there).mpr right⟩


theorem Nominal.pairing {r : Record} (nom : Nominal rs r) (_flags : ∀ r ∈ rs, Anchors r)
    (bind_ : BindsTypes (findDecl? rs Record.name) r.params ps (r.params.zip args)) :
    (r.pairRoots? rs args).isSome ↔ DeclaredPair rs r := nom.pairRoles bind_

theorem PairRoles.instantiated (roles : PairRoles rs) (mem : r ∈ rs) (nom : Nominal rs r)
    (flags : ∀ r ∈ rs, Anchors r) (bind_ : BindsTypes (findDecl? rs Record.name) r.params ps (r.params.zip args))
    (pair : r.pairedFields.isSome) : (r.pairRoots? rs args).isSome := by
  have vars : BindsTypes (findDecl? rs Record.name) r.params r.params (r.params.zip (r.params.map Ty.var)) := by
    apply BindsTypes.zip (by simp)
    intro t hit
    obtain ⟨n,member,rfl⟩ := List.mem_map.mp hit
    exact .var member
  exact (nom.pairing flags bind_).mpr ((nom.pairing flags vars).mp (roles r mem pair))

end Vive.Core.Typing
