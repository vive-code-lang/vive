-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Names
import ViveProofs.CoreSyntax.Ebnf.MethodRules
import ViveProofs.CoreSyntax.Physical.Bindings.Linked

/-! A checked method binding has the referenced application and its
    implementation, in that order, on one physical source line. -/
namespace ViveProofs.CoreSyntax.Ebnf.MethodRules
open Grammar (Rules Rule)
open Grammar.Rule (literal token ref)
open Vive.Core (MethodBinding)
open Physical.Bindings (Binding)

private theorem nl : Accepts g (token "NL") ws ↔ ws = ["\n"] := by
  constructor
  · intro d
    cases d with | token h => rw [eq_of_beq h]
  · rintro rfl; exact .token (by decide)

theorem binding_form (link : MethodRules g) :
    Accepts g (ref "storage-binding") ws ↔
      ∃ app impl, ws = ["bind",app,impl,"\n"] ∧ Generic app ∧ Generic impl := by
  rw [reference link.bindings, binding, keyword]
  simp only [sequence, generic_iff, nl]
  constructor
  · rintro ⟨_,rfl,_,_,rfl,⟨a,rfl,x⟩,_,_,rfl,⟨b,rfl,y⟩,rfl⟩
    exact ⟨a,b,rfl,x,y⟩
  · rintro ⟨a,b,rfl,x,y⟩
    exact ⟨_,rfl,[a],[b,"\n"],rfl,⟨a,rfl,x⟩,[b],["\n"],rfl,⟨b,rfl,y⟩,rfl⟩

theorem bound (link : MethodRules g) (ok : Binding scope path ln result) :
    Accepts g (ref "storage-binding") (ln.toLine.words ++ ["\n"]) := by
  obtain ⟨app,impl,_,_,words,args,_,decl,_⟩ := ok
  rw [words,link.binding_form]
  exact ⟨app,impl,rfl,.inl ⟨_,_,args⟩,.inr ⟨_,decl⟩⟩

theorem binding_iff (link : MethodRules g) (scope : Vive.Core.TypeScope) :
    Vive.Frontend.readBinding scope.resolve path ln = .ok out ↔
      Accepts g (ref "storage-binding") (ln.toLine.words ++ ["\n"]) ∧ Binding scope path ln out := by
  rw [Physical.Bindings.binding_iff scope]
  exact ⟨fun h => ⟨link.bound h,h⟩, And.right⟩

end ViveProofs.CoreSyntax.Ebnf.MethodRules
