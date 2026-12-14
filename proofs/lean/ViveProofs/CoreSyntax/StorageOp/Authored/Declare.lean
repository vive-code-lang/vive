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
      Grammar.Lexical.Name s.name true ∧ Grammar.Lexical.Name symbol ∧
      s.ty = .bytes ∧ s.live ∧ s.byteLiteral = some {data := #[], linked := some (symbol,0)} := by
  simp only [localSlot,marked,↓reduceIte] at read
  split at read <;> try contradiction
  rename_i name symbol fields
  split at read <;> try contradiction
  rename_i valid
  obtain ⟨nm,sym⟩ := Bool.and_eq_true_iff.mp valid
  cases read
  refine ⟨symbol,?_,(Grammar.Lexical.name_iff _ true).mp nm,(Grammar.Lexical.name_iff ..).mp sym,rfl,rfl,rfl⟩
  rw [←Text.Pattern.joined token ":bytes=",fields]
  rfl

private theorem slotName (scope : TypeScope)
    (ok : localSlot scope.resolve ps loc word = .ok s) : OperandName s.name := by
  by_cases marked : word.contains '='
  · obtain ⟨_,_,name,_⟩ := linked_local marked ok
    exact .inl name
  simp only [localSlot,marked,if_false,pure_bind] at ok
  obtain ⟨_,slot,result⟩ := bind_ok ok
  cases result
  obtain ⟨_,_,_,_,_,_,_,_,name,_,_,rfl⟩ := (Resolved.slot_iff scope).mp slot
  exact .inl name.1

theorem declared (scope : TypeScope) (ok : SlotNames r.locals.toList)
    (h : declare scope.resolve r loc ws = .ok next) : next.proc = r.proc ∧ SlotNames next.locals.toList := by
  unfold declare at h
  obtain ⟨decoded,extra,h⟩ := bind_ok h
  obtain ⟨_,_,xs⟩ := bind_ok (Linked.problem_iff.mp extra)
  have valid : SlotNames decoded := by
    intro s m
    obtain ⟨word,_,one⟩ := ((Linked.mapped _ _ xs).2 _).mp m
    left
    dsimp only at one
    split at one
    · split at one
      · rename_i label found
        split at one
        · obtain ⟨_,_,done⟩ := bind_ok one
          cases done
          right
          exact (Grammar.Lexical.quotedOperand_iff _).mp (by simp [found])
        · exact slotName scope one
      · exact slotName scope one
    · exact slotName scope one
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
