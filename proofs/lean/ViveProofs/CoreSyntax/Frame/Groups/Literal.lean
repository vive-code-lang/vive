-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Entry

/-! A formal's entry token begins with its declared identifier.
    Reading its physical layout yields that same unbranded name. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Formal Field)
open Header (Name)
open Grammar.Lexical (Initial)

private def suffix (x : Formal) := if x.live then ':' :: (x.type.getD "word").toList else []

private theorem emits (x : Formal) : (Field.slot x).entryToken.toList = x.name.toList ++ suffix x := by
  cases v : x.live <;> simp [Field.entryToken,v,suffix]

theorem name_part (x : Formal) (valid : Name x.name) : fieldName (Field.slot x).entryToken = x.name := by
  have clean := valid.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Initial; decide)
  have all : ∀ c ∈ x.name.toList, c != ':' := fun c m => bne_iff_ne.mpr fun e => clean (e ▸ m)
  unfold fieldName
  rw [emits,List.takeWhile_append_of_pos all]
  cases b : x.live <;> simp [suffix,b]

private theorem begins (x : Formal) (valid : Name x.name) : ∀ c, marked c (Field.slot x).entryToken → Initial c := by
  obtain ⟨c,cs,words,first⟩ := valid.first
  intro a m
  rw [marked,emits,words] at m
  cases Option.some.inj m
  exact first

theorem individual (x : Formal) (valid : Name x.name) :
    ¬ marked '%' (Field.slot x).entryToken ∧ (atom (Field.slot x).entryToken).slots = [⟨x.name,none⟩] := by
  let w := (Field.slot x).entryToken
  have reserved (c) (r : ¬Initial c) : ¬marked c w := fun m => r (begins x valid c m)
  have no := reserved '@' (by unfold Initial; decide)
  have here : w ≠ "-" := by
    intro bad
    apply reserved '-' (by unfold Initial; decide)
    rw [bad]; rfl
  refine ⟨reserved '%' (by unfold Initial; decide),?_⟩
  have e : ¬(w = "-" ∨ w.toList.head? = some '@') := not_or.mpr ⟨here,no⟩
  change (atom w).slots = _
  simp only [atom,if_neg e]
  rw [show fieldName w = x.name from name_part x valid]

theorem capability (mark : marked '@' w) : ¬ marked '%' w ∧ (atom w).slots = [] := by
  have h : w.toList.head? = some '@' := mark
  simp only [marked,atom,h,Option.some.injEq]
  simp

end ViveProofs.CoreSyntax.Schemas.Groups

