-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Slots
import ViveProofs.CoreSyntax.Resolved.Arguments

/-! TYPE is one physical type annotation. Its interior has a
    recursive storage type followed by optional loan origins. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Supplies)
open Grammar.Rule (token ref seq optional)
open Vive.Core (TypeExpr TypeScope)
open Vive.Frontend.Header (annotation)

def TypeWord (w : String) := ∃ raw origins tree, Resolved.Annotation w raw origins ∧ Types.Form raw tree

theorem typeWord_iff (w : String) : vocabulary.token "TYPE" w ↔ TypeWord w := by
  change (annotation "" w >>= fun ann => TypeExpr.read ann.1).isOk ↔ _
  simp only [isOk_iff,Header.bind_iff,TypeWord]
  constructor
  · rintro ⟨tree,⟨raw,o⟩,a,t⟩
    exact ⟨_,_,_,Resolved.annotation_iff.mp a,Types.read_iff.mp t⟩
  · rintro ⟨raw,o,t,a,f⟩
    exact ⟨t,(raw,o),Resolved.annotation_iff.mpr a,Types.read_iff.mpr f⟩

theorem typeWord_token : Accepts g (token "TYPE") ws ↔ ∃ w, ws = [w] ∧ TypeWord w := by
  rw [token_iff]
  simp only [typeWord_iff]

theorem TypeWord.storage (word : TypeWord w) (s : Supplies g slots) (cs : Supplies g constructors) (ns : Numbers g) :
    Packed g (.seq (ref "storage-type") (.optional (ref "slot-origins"))) (Text.compact w) := by
  obtain ⟨_,_,_,ann,types⟩ := word
  exact type_with_origins s cs ns ann types

theorem TypeWord.named (h : Header.Name n) (atom : n ≠ "array") : TypeWord n := by
  have clean := h.excludes (c := '@') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  exact ⟨n,none,_,.plain (.last clean),Types.simple h atom⟩

theorem TypeWord.vacant : TypeWord "vacant" := by
  apply named _ (by decide)
  unfold Header.Name Grammar.Lexical.Name
  change Grammar.Lexical.Initial 'v' ∧ ∀ c ∈ ['a','c','a','n','t'], Grammar.Lexical.Subsequent c true
  simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide

theorem TypeWord.argument (scope : TypeScope) (read : Resolved.Argument scope.resolve ps loc s f arg) :
    TypeWord (Resolved.spelling s f) := by
  obtain ⟨_,_,_,ann,ok,_⟩ := read
  obtain ⟨_,term,_⟩ := (Types.resolve_iff scope).mp ok
  exact ⟨_,_,_,ann,term⟩

end ViveProofs.CoreSyntax.Ebnf
