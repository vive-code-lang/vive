-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Join
import ViveProofs.Text.Trim
import ViveProofs.Wire.Decimal
import ViveProofs.Grammar.Identifier
import Vive.Surface.Frame.Origins

/-! A single physical source row excludes LF. Substitutions,
    marked assembly and generated lookup columns must preserve
    this property for row-indexed origins to follow the joined text. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
namespace Lines

def Single (s : String) := '\n' ∉ s.toList

def Written (xs : List String) := ∀ s ∈ xs, Single s

def OutputRows (xs : List ExpandedRow) := ∀ r ∈ xs, Single r.text

instance (s : String) : Decidable (Single s) := inferInstanceAs (Decidable ('\n' ∉ s.toList))

theorem Single.append (a : Single x) (b : Single y) : Single (x ++ y) := by
  change '\n' ∉ x.toList ++ y.toList
  exact fun h => (List.mem_append.mp h).elim a b

theorem take_eq (s : String) (n : Nat) : (s.take n).toList = s.toList.take n := by
  have h : Text.Suffix s 0 (s.toList.take n ++ s.toList.drop n) := by simpa using Text.Suffix.start s
  have bound : 0 + s.toSubstring.nextn n ⟨0⟩ = (⟨0 + Text.width (s.toList.take n)⟩ : String.Pos) := by
    rw [(Text.Suffix.start s).taken]; apply String.Pos.ext
    simp
  change (s.extract ⟨0⟩ (0 + s.toSubstring.nextn n ⟨0⟩)).toList = _
  rw [bound,h.extract]
  rfl

theorem Single.extract {s : String} (h : Single s) (b e : String.Pos) :
    Single (s.extract b e) := by
  have parts (cs : List Char) (ok : '\n' ∉ cs) (i : String.Pos) :
      '\n' ∉ String.extract.go₁ cs i b e ∧ '\n' ∉ String.extract.go₂ cs i e := by
    induction cs generalizing i with
    | nil => simp [String.extract.go₁,String.extract.go₂]
    | cons c cs ih =>
      simp only [List.mem_cons,not_or] at ok
      obtain ⟨first,keep⟩ := ih ok.2 (i+c)
      simp only [String.extract.go₁,String.extract.go₂]
      split <;> split <;> simp [first,keep,ok.1]
  change Single (if b.byteIdx ≥ e.byteIdx then "" else String.mk (String.extract.go₁ s.data 0 b e))
  split
  · decide
  · exact (parts _ h 0).1

theorem Single.drop (ok : Single s) (n : Nat) : Single (s.drop n) := by
  change '\n' ∉ (s.drop n).data
  rw [Text.drop_eq]
  exact fun m => ok (List.mem_of_mem_drop m)

theorem Single.takeWhile (ok : Single s) (p) : Single (s.takeWhile p) := by
  rw [Text.takeWhile]
  intro m
  apply ok
  rw [←List.takeWhile_append_dropWhile (l:=s.toList) (p:=p)]
  exact List.mem_append_left _ m

theorem Written.join (h : Written xs) (clean : Single sep) : Single (String.intercalate sep xs) := by
  induction xs with
  | nil => exact (by decide : Single "")
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp h
    by_cases more : xs = []
    · subst xs; exact head
    · rw [Text.intercalate_cons _ _ _ more]
      exact (head.append clean).append (ih rest)

theorem Written.append (a : Written xs) (b : Written ys) : Written (xs++ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem Written.value {i : Nat} (h : Written xs) (mem : xs[i]? = some s) : Single s := h s (List.mem_of_getElem? mem)

theorem Written.at_ {xs : Array String} (h : Written xs.toList) (i : Nat) : Single xs[i]! := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  cases hit : xs[i]? with
  | none => exact (by decide : Single "")
  | some x => exact h.value (i:=i) (by simpa)

theorem OutputRows.append (a : OutputRows xs) (b : OutputRows ys) : OutputRows (xs++ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem OutputRows.written (h : OutputRows xs) : Written (xs.map ExpandedRow.text) := by
  intro _ mem
  obtain ⟨r,at_,rfl⟩ := List.mem_map.mp mem
  exact h r at_

theorem number (n : Nat) : Single (toString n) := by
  intro c; have digit := (Wire.Numeral.rendered n).digits _ c
  rw [show '\n'.isDigit = false by decide] at digit
  contradiction

theorem integer (n : Int) : Single (toString n) := by
  cases n with
  | ofNat x => exact number x
  | negSucc x => exact (by decide : Single "-").append (number (x+1))

theorem name (h : Grammar.Lexical.Name s allow) : Single s :=
  h.excludes (by cases allow <;> unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial <;> decide)

end Lines

end ViveProofs.Parser.Family
