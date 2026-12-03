-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! The exact scalar sequence produced by Lean's CRLF normalization. -/
namespace ViveProofs.Text

namespace LineEndings

def normalize : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: tail => '\n' :: normalize tail
  | c :: cs => c :: normalize cs

private theorem inside (h : Suffix s i (c :: cs)) : ¬s.atEnd ⟨i⟩ := by
  have bound := h.inside
  simp [String.atEnd,bound]

private theorem last (h : Suffix s i []) : s.atEnd ⟨i⟩ := by simp [String.atEnd,h.empty]

private theorem next {s : String} (h : Suffix s i (c :: cs)) (ok) : s.next' ⟨i⟩ ok = ⟨i+c.utf8Size⟩ := by
  simp only [String.next',h.char,shift_pos]

private theorem get {s : String} (h : Suffix s i (c :: cs)) (ok) : s.get' ⟨i⟩ ok = c := h.char

private theorem following (h : Suffix s i cs) : (¬s.atEnd ⟨i⟩ ∧ (s.get ⟨i⟩ == '\n')) ↔ cs.head? = some '\n' := by
  cases cs with
  | nil => simp [last h]
  | cons d ds => simp [inside h,h.char]

private theorem pair (h : Suffix s i ('\r' :: '\n' :: cs)) :
    String.crlfToLf.go s acc base ⟨i⟩ =
      String.crlfToLf.go s (acc ++ s.extract base ⟨i⟩) ⟨i+1⟩ ⟨i+2⟩ := by
  rw [String.crlfToLf.go.eq_1,dif_neg (inside h)]
  have lf : Suffix s (i+1) ('\n' :: cs) := h.tail
  simp only [get h,next h,next lf,inside lf,lf.char,beq_self_eq_true,not_false_eq_true,
    and_true,↓reduceDIte,show '\r'.utf8Size = 1 from rfl,show '\n'.utf8Size = 1 from rfl]
  rfl

private theorem one (h : Suffix s i (c :: cs)) (other : ¬(c = '\r' ∧ cs.head? = some '\n')) :
    String.crlfToLf.go s acc base ⟨i⟩ = String.crlfToLf.go s acc base ⟨i+c.utf8Size⟩ := by
  rw [String.crlfToLf.go.eq_1,dif_neg (inside h)]
  simp only [get h,next h]
  split
  · rename_i both
    exact False.elim (other ⟨beq_iff_eq.mp both.2.1,(following h.tail).mp ⟨both.1,both.2.2⟩⟩)
  · rfl

private theorem first (h : Suffix s 0 xs) : s = String.mk xs := by
  obtain ⟨before,rfl,eq⟩ := h
  by_cases empty : before = []
  · simp [empty]
  · have := width_pos empty; omega

private theorem result (xs : List Char) (h : Suffix s i (pre ++ xs)) (initial : i = 0 → acc = "") :
    String.crlfToLf.go s acc ⟨i⟩ ⟨i + width pre⟩ = acc ++ String.mk (pre ++ normalize xs) := by
  induction xs using normalize.induct generalizing i pre acc with
  | case1 =>
    rw [String.crlfToLf.go.eq_1,dif_pos (last h.advance)]
    rw [h.extract]
    by_cases zero : i = 0
    · subst i
      rw [initial rfl,first h]
      simp [normalize]
    · have bad : (⟨i⟩ : String.Pos) ≠ 0 := fun eq => zero (String.Pos.mk.inj eq)
      simp [bad,normalize]
  | case2 cs ih =>
    rw [pair h.advance,h.extract]
    have carry : Suffix s (i + width pre + 1) (['\n'] ++ cs) := h.advance.tail
    have rest := ih (acc := acc ++ String.mk pre) carry (by omega)
    change String.crlfToLf.go s _ _ ⟨i + width pre + 2⟩ = _ at rest
    rw [rest,normalize]
    apply String.ext
    simp [List.append_assoc]
  | case3 c cs no ih =>
    have ne : ¬(c = '\r' ∧ cs.head? = some '\n') := by
      rintro ⟨rfl,hit⟩
      cases cs with
      | nil => contradiction
      | cons d ds => cases Option.some.inj hit; exact no _ rfl rfl
    rw [one h.advance ne]
    have carry : Suffix s i ((pre ++ [c]) ++ cs) := by simpa [List.append_assoc] using h
    have rest := ih carry initial
    simp only [width_append,width_cons,width_nil,Nat.add_zero,←Nat.add_assoc] at rest
    rw [rest,normalize.eq_3 c cs no]
    simp [List.append_assoc]

theorem exact_ (s : String) : s.crlfToLf = String.mk (normalize s.toList) := by
  have h := result s.toList (pre := []) (Suffix.start s) (acc := "") (fun _ => rfl)
  simpa [String.crlfToLf] using h

end LineEndings

end ViveProofs.Text
