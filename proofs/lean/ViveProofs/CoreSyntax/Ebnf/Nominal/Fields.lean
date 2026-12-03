-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words

/-! Both orders of the two field markers are admitted, each
    occurring at most once before the packed slot. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Grammar.Rule (ref many)
open Physical.Nominal (Marker Fields)

private def Marks (xs : List String) :=
  xs = [] ∨ xs = ["read"] ∨ xs = ["order"] ∨ xs = ["read","order"] ∨ xs = ["order","read"]

private theorem grows (ok : Marks xs) (m : Marker x) (free : x ∉ xs) : Marks (x::xs) := by
  rcases ok with rfl | rfl | rfl | rfl | rfl <;> rcases m with rfl | rfl <;> simp [Marks] at *

private theorem marks (r : Rules g) (h : Marks flags_) : Written g (opt "field-markers") flags_.reverse := by
  have order : Grammar.Grants g "field-markers" (flags "order" "read") := r.forms _ _ (by simp [shapes])
  have read : Grammar.Grants g "field-markers" (flags "read" "order") := r.forms _ _ (by simp [shapes])
  have o := Written.lit (g := g) "order"
  have v := Written.lit (g := g) "read"
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact Written.absent
  · exact ((v.seq Written.absent).grant read).present
  · exact ((o.seq Written.absent).grant order).present
  · exact ((o.seq v.present).grant order).present
  · exact ((v.seq o.present).grant read).present

private theorem sequence (r : Rules g) (h : Fields scope raw ws ms fs rs) (valid : Marks ms) :
    Written g (many (ref "record-field")) (ms.reverse ++ ws) := by
  induction h with
  | done => exact Written.nil
  | flag m fresh _ ih => simpa using ih (grows valid m fresh)
  | field _ item _ ih =>
    have member := ((marks r valid).seq (r.slot item.1)).grant (r.forms "record-field" field (by simp [shapes]))
    simpa using member.more (ih (.inl rfl))

theorem members (r : Rules g) (h : Fields scope raw ws [] fs rs) : Written g (many (ref "record-field")) ws :=
  sequence r h (.inl rfl)

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
