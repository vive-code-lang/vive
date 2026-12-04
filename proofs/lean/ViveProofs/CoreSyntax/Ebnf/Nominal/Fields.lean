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
    have member := ((marks r valid).seq ((Written.nil (a := name)).seq (r.slot item.1))).grant (r.forms "record-field" field (by simp [shapes]))
    simpa using member.more (ih (.inl rfl))

open Vive.Source (RecordMembers)

private theorem tailFields (xs : List String) (h : Fields scope raw (xs ++ ys) ms fs rs) :
    ∃ ms' fs' rs', Fields scope raw ys ms' fs' rs' := by
  induction xs generalizing ms fs rs with
  | nil => exact ⟨_,_,_,h⟩
  | cons _ xs ih =>
    cases h with
    | flag _ _ rest | field _ _ rest => exact ih rest

private theorem expanded (r : Rules g) (ws : List String) (valid : Marks flags_)
    (names : ∀ x ∈ ns, Header.Name x)
    (out : RecordMembers.expand flags_ ns ws = some ys)
    (h : Fields scope raw ys flags_ fs rs) :
    Written g (many (ref "record-field")) (flags_.reverse ++ ns.reverse ++ ws) := by
  induction ws generalizing ns flags_ fs rs ys with
  | nil =>
    simp [RecordMembers.expand] at out
    obtain ⟨rfl,rfl⟩ := out
    cases h
    exact Written.nil
  | cons x ws ih =>
    rw [RecordMembers.expand] at out
    split at out
    · rename_i bare
      have ok := (Grammar.Lexical.name_iff _ _).mp (Bool.and_eq_true_iff.mp bare).1
      have names' : ∀ y ∈ x::ns, Header.Name y := by simpa using And.intro ok names
      simpa [List.append_assoc] using ih valid names' out h
    · split at out
      · rename_i marker
        simp [Option.map_eq_some'] at out
        obtain ⟨rfl,_,tail,rfl⟩ := out
        cases h with
        | field no => exact (no ((Physical.Nominal.marker_iff x).mp marker)).elim
        | flag m fresh next => simpa using ih (grows valid m fresh) (by simp) tail next
      · rename_i plain
        obtain ⟨ty,_,tail⟩ := Option.bind_eq_some.mp out
        obtain ⟨zs,rest,done⟩ := Option.bind_eq_some.mp tail
        cases done
        obtain ⟨_,_,_,last⟩ := tailFields _ h
        cases last with
        | flag m => exact (plain ((Physical.Nominal.marker_iff x).mpr m)).elim
        | field _ item next =>
          have prefix_ : Written g (many name) ns.reverse :=
            Written.many (fun n mem => Written.name (names n (by simpa using mem)))
          have block := ((marks r valid).seq (prefix_.seq (r.slot item.1))).grant
            (r.forms "record-field" field (by simp [shapes]))
          have tail := ih (.inl rfl) (by simp) rest next
          simpa [List.append_assoc] using block.more tail

theorem members (r : Rules g) {m : RecordMembers} (h : Fields scope raw m.productFields [] fs rs) :
    Written g (many (ref "record-field")) m.fields := by
  unfold RecordMembers.productFields at h
  split at h
  · cases e : RecordMembers.expand [] [] m.fields with
    | none => rw [e] at h; exact sequence r h (.inl rfl)
    | some ys => rw [e] at h; exact expanded r _ (.inl rfl) (by simp) e h
  · exact sequence r h (.inl rfl)

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
