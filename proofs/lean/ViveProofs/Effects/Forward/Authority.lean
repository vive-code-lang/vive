-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Forward

/-! Physical package aliases derive their callable grant from the
    first shared signature on the way to the value implementation.
    A terminal declaration supplies an omitted bound as well. -/
namespace ViveProofs.Effects.Forward
open Vive.Surface Vive.Surface.Resolve

inductive Authority (ds : Declarations) : String → String → FunctionDecl → Prop where
  | supplied (decl : (ds.get! n).decl.value = .function f) (ann : f.effects.isSome) : Authority ds n n f
  | leaf (decl : (ds.get! n).decl.value = .function f) (plain : Terminal f) : Authority ds n n f
  | alias (decl : (ds.get! n).decl.value = .function f) (link : f.body = .forwarding t bs)
      (free : f.effects = none) (next : Authority ds t.text k source) : Authority ds n k source

theorem Authority.source (a : Authority ds n k f) :
    (ds.get! k).decl.value = .function f ∧ (Terminal f ∨ f.effects.isSome) ∧ (k = n ∨ Below ds k n) := by
  induction a with
  | supplied decl present => exact ⟨decl,.inr present,.inl rfl⟩
  | leaf decl plain => exact ⟨decl,.inl plain,.inl rfl⟩
  | alias decl link _ _ ih =>
    obtain ⟨value,kind,path⟩ := ih
    refine ⟨value,kind,.inr ?_⟩
    rcases path with rfl | more
    · exact .single ⟨_,_,_,decl,link,rfl⟩
    · exact more.tail ⟨_,_,_,decl,link,rfl⟩

theorem Authority.here (a : Authority ds n k f) (found : (ds.get! n).decl.value = .function b)
    (supplied : Terminal b ∨ b.effects.isSome) : k = n ∧ f = b := by
  cases a with
  | supplied decl _ | leaf decl _ => exact ⟨rfl,DeclValue.function.inj (decl.symm.trans found)⟩
  | alias decl link empty _ =>
    cases DeclValue.function.inj (decl.symm.trans found)
    rcases supplied with plain | yes
    · exact (plain _ _ link).elim
    · simp [empty] at yes

theorem Authority.unique (a : Authority ds n k f) (b : Authority ds n p g) : k = p ∧ f = g := by
  induction a with
  | supplied decl yes =>
    obtain ⟨rfl,rfl⟩ := b.here decl (.inr yes)
    exact ⟨rfl,rfl⟩
  | leaf decl term =>
    obtain ⟨rfl,rfl⟩ := b.here decl (.inl term)
    exact ⟨rfl,rfl⟩
  | alias decl link free _ ih =>
    cases b with
    | supplied src yes =>
      cases DeclValue.function.inj (decl.symm.trans src)
      simp [free] at yes
    | leaf src no =>
      cases DeclValue.function.inj (decl.symm.trans src)
      exact (no _ _ link).elim
    | alias src route _ next =>
      cases DeclValue.function.inj (decl.symm.trans src)
      obtain ⟨rfl,_⟩ := FunctionBody.forwarding.inj (link.symm.trans route)
      exact ih next

theorem Resolves.authority (a : Resolves (.shared contracts) ds n f) : ∃ k src, Authority ds n k src ∧ f.effects = src.effects := by
  induction a with
  | direct decl plain => exact ⟨_,_,.leaf decl plain,rfl⟩
  | @next n alias t bs target fn decl link _ made ih =>
    have effect := (applied made).1.2
    cases hit : alias.effects with
    | some bound => exact ⟨_,_,.supplied decl (by simp [hit]),by simp [effect,ForwardPolicy.effects,hit]⟩
    | none =>
      obtain ⟨k,src,path,grant⟩ := ih
      exact ⟨k,src,.alias decl link hit path,by simp [effect,ForwardPolicy.effects,hit,grant]⟩

theorem Resolves.supplies (a : Resolves (.shared contracts) ds n f) (source : Authority ds n k src) : f.effects = src.effects := by
  obtain ⟨_,_,authority,eff⟩ := a.authority
  cases (authority.unique source).2
  exact eff

theorem Resolves.implementation (a : Resolves policy ds n f) (val : (ds.get! n).decl.value = .function raw) :
    f.typeParameters = raw.typeParameters ∧ f.implementationEffects = raw.implementationEffects := by
  cases a with
  | direct src _ =>
    cases DeclValue.function.inj (src.symm.trans val)
    exact ⟨rfl,rfl⟩
  | next src _ _ made =>
    cases DeclValue.function.inj (src.symm.trans val)
    exact (applied made).2.2

end ViveProofs.Effects.Forward
