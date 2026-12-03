-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Projection

/-! A package forward resolves by a finite chain of qualified,
    visible imports, followed by projection of each public header. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package

inductive Resolves (s : Scope) : Interface → String → Member → Prop
  | member {m : Interface} {n : String} {f : Member} (hit : m.members[n]? = some f) : Resolves s m n f
  | alias {m : Interface} {n : String} {d : Vive.Surface.Decl} {r : ForwardTarget} {f out : Member}
      (absent : m.members[n]? = none) (decl : m.forwards[n]? = some d) (route : Destination s m d r)
      (target : Resolves s r.owner r.callee f) (adapt : Projection s m d r f out) : Resolves s m n out

theorem Resolves.unique (coh : Coherent s) (a : Resolves s m n f) (b : Resolves s m n g) : f = g := by
  induction a generalizing g with
  | member hit =>
    cases b with
    | member got => exact Option.some.inj (hit.symm.trans got)
    | alias no => cases hit.symm.trans no
  | alias no d route _ adapted ih =>
    cases b with
    | member hit => cases no.symm.trans hit
    | alias _ decl dst next project =>
      cases Option.some.inj (d.symm.trans decl)
      cases route.unique coh dst
      cases ih next
      exact adapted.unique coh project

abbrev Entry := Interface × String

def Depends (s : Scope) (target from_ : Entry) :=
  from_.1.members[from_.2]? = none ∧ ∃ d r, from_.1.forwards[from_.2]? = some d ∧
    Destination s from_.1 d r ∧ target = (r.owner,r.callee)

abbrev Below (s : Scope) := Relation.TransGen (Depends s)

theorem Resolves.accessible (h : Resolves s m n f) (coh : Coherent s) : Acc (Depends s) (m,n) := by
  induction h with
  | member hit =>
    constructor
    rintro _ ⟨no,_⟩
    cases hit.symm.trans no
  | alias no d route _ _ ih =>
    constructor
    rintro _ ⟨_,_,_,decl,dst,rfl⟩
    cases Option.some.inj (d.symm.trans decl)
    cases route.unique coh dst
    exact ih

theorem Resolves.acyclic (h : Resolves s m n f) (coh : Coherent s) : ¬ Below s (m,n) (m,n) := by
  have irref {α : Type} {r : α → α → Prop} {x : α} (h : Acc r x) : ¬r x x := by
    induction h with | intro x _ ih => intro bad; exact ih x bad bad
  exact irref (h.accessible coh).transGen

theorem Resolves.declared (h : Resolves s m n f) : n ∈ m.members ∨ n ∈ m.forwards := by
  cases h with
  | member hit => left; simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
  | alias _ hit => right; simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

/-- Every used effect token belongs to the original terminal member.
    A nonempty chain ends at a member visible to its direct importer. -/
theorem Resolves.origin (h : Resolves s m n f) :
    ∃ owner name target, owner.members[name]? = some target ∧ f.effects = target.effects ∧
      ((owner = m ∧ name = n ∧ f = target) ∨ (Below s (owner,name) (m,n) ∧ Known s owner ∧ target.public)) := by
  induction h with
  | member hit => exact ⟨_,_,_,hit,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | @alias m n d r f out no decl route next adapted ih =>
    have edge : Depends s (r.owner,r.callee) (m,n) := ⟨no,d,r,decl,route,rfl⟩
    obtain ⟨owner,name,target,hit,copy,leaf⟩ := ih
    refine ⟨owner,name,target,hit,adapted.effects.trans copy,.inr ?_⟩
    rcases leaf with ⟨rfl,rfl,_⟩|⟨path,known,pub⟩
    · exact ⟨.single edge,route.known,route.public hit⟩
    · exact ⟨path.tail edge,known,pub⟩

theorem Resolves.terminal (h : Resolves s m n f) (alias : m.members[n]? = none) :
    ∃ owner name target, Below s (owner,name) (m,n) ∧ Known s owner ∧ owner.members[name]? = some target ∧
      target.public ∧ f.effects = target.effects := by
  obtain ⟨u,k,t,hit,bound,where_⟩ := h.origin
  rcases where_ with ⟨rfl,rfl,_⟩|⟨path,known,pub⟩
  · cases alias.symm.trans hit
  · exact ⟨u,k,t,path,known,hit,pub,bound⟩

end ViveProofs.Effects.Package
