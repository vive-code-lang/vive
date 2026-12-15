-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Selections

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

private theorem marker (m : Marker x) : ':' ∉ x.toList := by
  rcases m with rfl | rfl <;> decide

private theorem sequence (r : Rules g) (h : Fields scope raw ws ms fs rs)
    (src : Spelling g ws original) (valid : Marks ms) :
    Written g (many (ref "record-field")) (ms.reverse ++ original) := by
  induction h generalizing original with
  | done => cases src; exact Written.nil
  | flag m fresh _ ih =>
    cases src with
    | cons word _ rest =>
      rw [word (marker m)]
      simpa using ih rest (grows valid m fresh)
  | field _ item _ ih =>
    cases src with
    | cons _ slot rest =>
      have member := ((marks r valid).seq ((Written.nil (a:=member)).seq (slot item))).grant
        (r.forms "record-field" field (by simp [shapes]))
      simpa [List.append_assoc] using member.more (ih rest (.inl rfl))

open Vive.Source (RecordMembers memberName)

private theorem tailFields (xs : List String) (h : Fields scope raw (xs ++ ys) ms fs rs) :
    ∃ ms' fs' rs', Fields scope raw ys ms' fs' rs' := by
  induction xs generalizing ms fs rs with
  | nil => exact ⟨_,_,_,h⟩
  | cons _ xs ih =>
    cases h with
    | flag _ _ rest | field _ _ rest => exact ih rest

private theorem expanded (r : Rules g) (ws : List String) (src : Spelling g ws original) (valid : Marks flags_)
    (names : ∀ x ∈ ns, Header.Name (memberName x))
    (out : RecordMembers.expand flags_ ns ws = some ys)
    (h : Fields scope raw ys flags_ fs rs) :
    Written g (many (ref "record-field")) (flags_.reverse ++ ns.reverse ++ original) := by
  rw [Physical.Nominal.groups_order] at out
  induction ws generalizing ns flags_ fs rs ys original with
  | nil =>
    simp [Physical.Nominal.groups] at out
    obtain ⟨rfl,rfl⟩ := out
    cases h; cases src
    exact Written.nil
  | cons x ws ih =>
    cases src
    rename_i single slot remaining
    rw [Physical.Nominal.groups] at out
    split at out
    · rename_i bare
      have ok := (Grammar.Lexical.name_iff _ _).mp (Bool.and_eq_true_iff.mp bare).1
      have names' : ∀ y ∈ x::ns, Header.Name (memberName y) := by simpa using And.intro ok names
      rw [single (Grammar.Lexical.member_no_colon ok)]
      simpa [List.append_assoc] using ih remaining valid names' out h
    · split at out
      · rename_i flag
        simp [Option.map_eq_some'] at out
        obtain ⟨rfl,_,tail,rfl⟩ := out
        cases h with
        | field no => exact (no ((Physical.Nominal.marker_iff x).mp flag)).elim
        | flag m fresh next =>
          rw [single (marker m)]
          simpa using ih remaining (grows valid m fresh) (by simp) tail next
      · rename_i plain
        obtain ⟨ty,_,tail⟩ := Option.bind_eq_some.mp out
        obtain ⟨zs,rest,done⟩ := Option.bind_eq_some.mp tail
        cases done
        obtain ⟨_,_,_,last⟩ := tailFields _ h
        cases last with
        | flag m => exact (plain ((Physical.Nominal.marker_iff x).mpr m)).elim
        | field _ item next =>
          have prefix_ : Written g (many member) ns.reverse :=
            Written.many (fun n mem => memberWord (names n (by simpa using mem)))
          have block := ((marks r valid).seq (prefix_.seq (slot item))).grant
            (r.forms "record-field" field (by simp [shapes]))
          have tail := ih remaining (.inl rfl) (by simp) rest next
          simpa [List.append_assoc] using block.more tail

theorem members (r : Rules g) {m : RecordMembers} (h : Fields scope raw m.productFields [] fs rs) :
    Written g (many (ref "record-field")) m.fields := by
  have src := r.selections m.fields
  simp only [RecordMembers.productFields,RecordMembers.product] at h
  split at h
  · cases e : RecordMembers.expand [] [] (RecordMembers.selections m.fields).1 with
    | none => rw [e] at h; exact sequence r h src (.inl rfl)
    | some ys => rw [e] at h; exact expanded r _ src (.inl rfl) (by simp) e h
  · exact sequence r h src (.inl rfl)

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
