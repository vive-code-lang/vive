-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Scope
import ViveProofs.CoreSyntax.Linked.Ordinary
import ViveProofs.CoreSyntax.Resolved.Slots
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Text.Pattern

/-! The physical locals clause collects the names of decoded
    slots, including when several clauses precede the body. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend.Body
open Result (bind_ok)

/-- The source names both the immutable local and the symbol whose
    extent must still be resolved before admission. -/
theorem linked_local (marked : token.contains '=') (read : localSlot resolve ps loc token = .ok s) :
    ∃ symbol, token = s.name ++ ":bytes=" ++ symbol ∧
      Grammar.Lexical.Name s.name ∧ Grammar.Lexical.Name symbol ∧
      s.ty = .bytes ∧ s.live ∧ s.byteLiteral = some {data := #[], linked := some (symbol,0)} := by
  simp only [localSlot,marked,↓reduceIte] at read
  split at read <;> try contradiction
  rename_i name symbol fields
  split at read <;> try contradiction
  rename_i valid
  obtain ⟨nm,sym⟩ := Bool.and_eq_true_iff.mp valid
  cases read
  refine ⟨symbol,?_,(Grammar.Lexical.name_iff ..).mp nm,(Grammar.Lexical.name_iff ..).mp sym,rfl,rfl,rfl⟩
  rw [←Text.Pattern.joined token ":bytes=",fields]
  rfl

private theorem slots (scope : TypeScope)
    (h : List.mapM (localSlot scope.resolve ps loc) ws = .ok xs) : SlotNames xs := by
  intro s m
  obtain ⟨word,_,ok⟩ := ((Linked.mapped _ _ h).2 _).mp m
  by_cases marked : word.contains '='
  · obtain ⟨_,_,name,_⟩ := linked_local marked ok
    exact .inl (Grammar.Lexer.name_hyphen name)
  simp only [localSlot,marked,if_false,pure_bind] at ok
  obtain ⟨_,slot,result⟩ := bind_ok ok
  cases result
  obtain ⟨_,_,_,_,_,_,_,_,name,_,_,rfl⟩ := (Resolved.slot_iff scope).mp slot
  exact .inl name.1

theorem declared (scope : TypeScope) (ok : SlotNames r.locals.toList)
    (h : declare scope.resolve r loc ws = .ok next) : next.proc = r.proc ∧ SlotNames next.locals.toList := by
  unfold declare at h
  obtain ⟨_,extra,h⟩ := bind_ok h
  obtain ⟨_,_,xs⟩ := bind_ok (Linked.problem_iff.mp extra)
  have valid := slots scope xs
  obtain ⟨⟨_,_⟩,loop,h⟩ := bind_ok h
  cases h
  refine ⟨rfl,?_⟩
  let Inv := fun x : MProd (Array Slot) (Std.HashSet String) => SlotNames x.fst.toList
  apply Result.forIn_inv loop Inv ok
  intro x m state tr previous op
  dsimp only at op
  split at op
  · cases op
  cases op
  simp only [Inv]
  simpa using previous.push (valid x m)

end ViveProofs.CoreSyntax.StorageOp.Authored
