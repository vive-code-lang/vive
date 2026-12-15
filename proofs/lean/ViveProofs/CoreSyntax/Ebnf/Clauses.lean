-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Names
import ViveProofs.CoreSyntax.Header.Frame

/-! The storage grammar gives a single terminal to each complete
    entry or exit clause. A token for this vocabulary is an interval
    of whole physical words. Flattening recovers the source words. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Signature Field Exit)
open Grammar (Rule Rules)

def Slots (raw : List String) (xs : List Field) :=
  ∃ tokens, Header.Contents raw tokens ∧ Header.Entry tokens xs

private def localSlot (word : String) :=
  let name := word.takeWhile (· != ':')
  Vive.SourceSlots.operandLabel name ++ word.drop name.length

def clauses : Grammar.Vocabulary (List String) where
  literal key xs := xs == [key]
  token kind xs := match kind with
    | "TYPED-SLOTS" => (Signature.items xs >>= Signature.fields).isOk
    | "LOCAL-SLOTS" => (Signature.items (xs.map localSlot) >>= Signature.fields).isOk
    | "GROUPED-SLOTS" => (Signature.grouped xs).isOk
    | "LIVE-NAMES" => (Signature.exit xs).isOk
    | _ => match xs with
      | [w] => vocabulary.token kind w
      | _ => false

abbrev Grouped (g : Rules) := Grammar.Derives g clauses

namespace Grouped

theorem reference (found : g.lookup n = some term) : Grouped g (.ref n) ws ↔ Grouped g term ws := by
  constructor
  · intro d
    cases d with | ref hit body => cases Option.some.inj (hit.symm.trans found); exact body
  · exact .ref found

theorem atom : Grouped g (.token kind) ws ↔ ∃ xs, ws = [xs] ∧ clauses.token kind xs := by
  constructor
  · intro h; cases h with | token ok => exact ⟨_,rfl,ok⟩
  · rintro ⟨_,rfl,h⟩; exact .token h

theorem singleton (atom : kind ∉ ["TYPED-SLOTS","LOCAL-SLOTS","GROUPED-SLOTS","LIVE-NAMES"]) :
    clauses.token kind xs ↔ ∃ w, xs = [w] ∧ vocabulary.token kind w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at atom
  cases xs with
  | nil => simp [clauses,atom]
  | cons w rest => cases rest <;> simp [clauses,atom]

theorem slots (raw : List String) : clauses.token "TYPED-SLOTS" raw ↔ ∃ xs, Slots raw xs := by
  change (Signature.items raw >>= Signature.fields).isOk ↔ _
  simp only [isOk_iff, Header.bind_iff, Header.items_iff, Header.fields_iff, Slots]

theorem typed (raw : List String) :
    clauses.token "GROUPED-SLOTS" raw ↔ ∃ fs, Header.GroupedEntry raw fs := by
  change (Signature.grouped raw).isOk ↔ _
  simp only [isOk_iff,Header.grouped_iff]

theorem live (raw : List String) : clauses.token "LIVE-NAMES" raw ↔ ∃ e, Header.ExitClause raw e := by
  change (Signature.exit raw).isOk ↔ _
  simp only [isOk_iff, Header.exit_iff]

theorem name (xs : List String) : clauses.token "GENERIC-NAME" xs ↔ ∃ w, xs = [w] ∧ Generic w := by
  rw [singleton (by decide)]
  simp only [genericWord]

theorem choice : Grouped g (.seq (.alt a b) c) ws ↔
    Grouped g (.seq a c) ws ∨ Grouped g (.seq b c) ws := by
  constructor
  · intro proof
    cases proof with
    | seq first rest => cases first with
      | left h => exact .inl (.seq h rest)
      | right h => exact .inr (.seq h rest)
  · rintro (left | right)
    · cases left with | seq head tail => exact .seq (.left head) tail
    · cases right with | seq head tail => exact .seq (.right head) tail

theorem reassoc : Grouped g (.seq (.seq a b) c) ws ↔ Grouped g (.seq a (.seq b c)) ws := by
  constructor
  · intro proof
    cases proof with | seq first rest => cases first with
      | seq x y => rw [List.append_assoc]; exact .seq x (.seq y rest)
  · intro proof
    cases proof with | seq first rest => cases rest with
      | seq x y => rw [←List.append_assoc]; exact .seq (.seq first x) y

theorem next : Grouped g (.seq (.token kind) right) (xs :: rest) ↔
    clauses.token kind xs ∧ Grouped g right rest := by
  constructor
  · intro h
    generalize eq : xs :: rest = ws at h
    cases h with
    | seq a b =>
      cases a with
      | token ok =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨ok,b⟩
  · rintro ⟨v,more⟩; exact .seq (.token v) more

theorem keyword : Grouped g (.seq (.literal key) right) ws ↔
    ∃ rest, ws = [key] :: rest ∧ Grouped g right rest := by
  constructor
  · intro h
    cases h with
    | seq a b =>
      cases a with
      | literal same =>
        have := eq_of_beq same
        cases this
        exact ⟨_,rfl,b⟩
  · rintro ⟨_,rfl,h⟩; exact .seq (.literal (beq_self_eq_true _)) h

theorem optional : Grouped g (.seq (.optional (.literal key)) right) ws ↔
    Grouped g right ws ∨ ∃ rest, ws = [key] :: rest ∧ Grouped g right rest := by
  constructor
  · intro h
    cases h with
    | seq a b =>
      cases a with
      | absent => exact .inl b
      | present l => exact .inr (keyword.mp (.seq l b))
  · rintro (b | ⟨_,rfl,b⟩)
    · exact .seq .absent b
    · exact .seq (.present (.literal (beq_self_eq_true _))) b

theorem word : Grouped g (.seq (.literal key) right) ([w] :: rest) ↔
    w = key ∧ Grouped g right rest := by
  simp [keyword,and_assoc]

theorem modifier : Grouped g (.seq (.optional (.literal key)) right) ([w] :: rest) ↔
    Grouped g right ([w] :: rest) ∨ w = key ∧ Grouped g right rest := by
  simp [optional,and_assoc]

theorem newline : Grouped g (.token "NL") [["\n"]] := .token (by decide)

end Grouped
end ViveProofs.CoreSyntax.Ebnf
