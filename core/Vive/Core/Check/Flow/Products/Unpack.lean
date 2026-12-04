-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Opening

/-! Opening a record keeps every parent live and restores each
    nested position to the corresponding exact or paired role. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat} {held : Nat → Bool}

theorem Matched.unpack (h : Matched c g) (schema : Schema g) (reuse : AccessFacts.Reuse c g) (secure : Typing.Protects g)
    (seen : Typing.ActiveOrigins g s)
    (types : Typing.HasOperands g (.unpack src ids)) (ran : transfer c pc held s (.unpack src ids) = .ok out) :
    Typing.Obligations g s (.unpack src ids) := by
  intro o member
  have same := Option.mem_toList.mp member
  obtain ⟨ns,raw⟩ := h.namedAt member
  obtain ⟨ready,_,got⟩ := source_unpack ran
  obtain ⟨roots,issued,parts⟩ := routes raw got
  have actual := h.named src _ _ raw issued
  cases Option.some.inj (same.symm.trans actual)
  have bounds := Bounded.unpack types
  have payload := types.1.2
  have kind := Typing.fields_own payload
  obtain ⟨kept,at_⟩ := h.opening schema.signature reuse secure seen ready bounds.1 kind actual
  refine ⟨kept,fun _ => at_,?_⟩
  rintro ⟨i,ix⟩ hit
  dsimp only
  split
  · intro arg; contradiction
  rename_i loan
  intro named
  refine ⟨?_,by simp⟩
  rcases schema.root_shape bounds.1 kind actual with ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  · obtain ⟨_,built⟩ := parts
    obtain ⟨_,_,_,pos⟩ := h.nested payload built hit (Bool.eq_false_iff.mpr loan) named
    exact pos
  obtain ⟨_,built⟩ := parts
  have child := bounds.2 i (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))
  obtain ⟨_,part⟩ := h.pair (s := s) schema bounds.1 child payload hit built
  obtain ⟨_,_,_,pos⟩ := part named
  exact pos

end Vive.Core.Check.Flow.Product
