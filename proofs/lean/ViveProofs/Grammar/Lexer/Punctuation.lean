-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Position

/-! The production lexer uses an indexed byte table to avoid constructing
    a fresh spelling at each occurrence. Its rows agree with the declared
    one- and two-character punctuation. The shifts can take a percent
    sign, and the interval delimiter can take an equals sign. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

def singles : List Char := "{}();,:.+*<>=!?/%&|^[]-@".toList

def doubles : List (Char × Char) :=
  [('+','%'), ('-','%'), ('*','%'), ('=','='), (':','='), ('!','='),
   ('<','='), ('>','='), ('<','<'), ('>','>'), ('|','|'), ('&','&'),
   ('.','.'), ('-','>'), ('=','>')]

def shift (c : Char) := c = '<' ∨ c = '>'

instance (c : Char) : Decidable (shift c) := by unfold shift; infer_instance

def extra (mixed : Bool) (c : Char) := mixed = true ∧ (c = '$' ∨ c = '~')

inductive Punctuation (mixed : Bool) : Spelling
  | one (hit : c ∈ singles ∨ extra mixed c) : Punctuation mixed [c]
  | two (hit : (c,d) ∈ doubles) : Punctuation mixed [c,d]
  | three (hit : shift c) : Punctuation mixed [c,c,'%']
  | inclusive : Punctuation mixed ['.','.','=']

private def first (b : UInt8) := (singles.find? (ascii · == b)).map String.singleton |>.getD ""

private def rest (b : UInt8) := doubles.reverse.filterMap fun (c,d) =>
  if ascii c == b then some (ascii d, String.mk [c,d]) else none

private theorem lookup (b : UInt8) :
    symbols[b.toNat]?.getD ("",[]) = (first b, rest b) := by
  have table : ∀ i : Fin 256,
      symbols[(UInt8.ofFin i).toNat]?.getD ("",[]) = (first (UInt8.ofFin i), rest (UInt8.ofFin i)) := by
    decide +kernel
  simpa only [UInt8.ofFin_toFin] using table b.toFin

private theorem single_shape (m : c ∈ singles) : Plain c ∧ c.toNat ≠ 0 := by
  have all : ∀ c ∈ singles, Plain c ∧ c.toNat ≠ 0 := by decide +kernel
  exact all c m

private theorem pair_shape (m : (c,d) ∈ doubles) : c ∈ singles ∧ d ∈ singles := by
  have all : ∀ pair ∈ doubles, pair.1 ∈ singles ∧ pair.2 ∈ singles := by decide +kernel
  exact all _ m

private theorem shift_pair (s : shift c) : (c,c) ∈ doubles := by rcases s with rfl | rfl <;> decide

private theorem extra_shape (e : extra mixed c) : Plain c ∧ c ∉ singles := by
  rcases e.2 with rfl | rfl <;> decide

theorem Punctuation.begins (h : Punctuation mixed (c :: cs)) : c ∈ singles ∨ extra mixed c := by
  cases h with
  | one g => exact g
  | two g => exact .inl (pair_shape g).1
  | three g => exact .inl (pair_shape (shift_pair g)).1
  | inclusive => exact .inl (by decide)

theorem Punctuation.plain (h : Punctuation mixed ts) : Run Plain ts := by
  cases h with
  | one g =>
    simp only [Run, List.mem_singleton, forall_eq]
    rcases g with g | g
    · exact (single_shape g).1
    · exact (extra_shape g).1
  | two g =>
    have ⟨a,b⟩ := pair_shape g
    simp [Run, (single_shape a).1, (single_shape b).1]
  | three g =>
    have a := (pair_shape (shift_pair g)).1
    simp [Run, (single_shape a).1, show Plain '%' by decide]
  | inclusive => simp [Run, show Plain '.' by decide, show Plain '=' by decide]

private theorem first_scalar (c : Char) : first (lead c) = if c ∈ singles then String.singleton c else "" := by
  unfold first
  cases hit : singles.find? (ascii · == lead c) with
  | none =>
    have miss : c ∉ singles := fun m => List.find?_eq_none.mp hit c m
      (beq_iff_eq.mpr (single_shape m).1.1.lead.symm)
    simp [miss]
  | some d =>
    have m := List.mem_of_find?_eq_some hit
    have code := List.find?_some hit
    have found := beq_iff_eq.mp code
    have eq := (lead_eq (single_shape m).1.1).mp found.symm
    subst d
    simp [m]

private theorem rest_mem : (code,spelling) ∈ rest (lead c) ↔
    ∃ d, (c,d) ∈ doubles ∧ code = ascii d ∧ spelling = String.mk [c,d] := by
  rw [rest, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y⟩, m, hit⟩
    have member := List.mem_reverse.mp m
    dsimp only at hit
    split at hit
    · rename_i h
      have eq := (lead_eq (single_shape (pair_shape member).1).1.1).mp (beq_iff_eq.mp h).symm
      subst x
      cases Option.some.inj hit
      exact ⟨y, member, rfl, rfl⟩
    · contradiction
  · rintro ⟨d, member, rfl, rfl⟩
    refine ⟨(c,d), List.mem_reverse.mpr member, ?_⟩
    simp [(single_shape (pair_shape member).1).1.1.lead]

private theorem pair_of_hit (h : Suffix s i (c :: cs))
    (found : (rest (lead c)).find? (·.1 == byteAt s (i+1)) = some (code,spelling)) :
    ∃ d ds, cs = d :: ds ∧ (c,d) ∈ doubles ∧ spelling = String.mk [c,d] := by
  obtain ⟨d, pair, rfl, rfl⟩ := rest_mem.mp (List.mem_of_find?_eq_some found)
  have ⟨x,y⟩ := pair_shape pair
  have after := h.forward (single_shape x).1.1
  have code := List.find?_some found
  have same := (after.head_eq (single_shape y).1.1 (single_shape y).2).mp
    (beq_iff_eq.mp code).symm
  cases cs with
  | nil => contradiction
  | cons a ds =>
    cases Option.some.inj same
    exact ⟨_, ds, rfl, pair, rfl⟩

private theorem no_pair (h : Suffix s i (c :: d :: cs))
    (miss : (rest (lead c)).find? (·.1 == byteAt s (i+1)) = none) : (c,d) ∉ doubles := by
  intro pair
  have ⟨x,y⟩ := pair_shape pair
  have eq := (h.forward (single_shape x).1.1).byte
  rw [(single_shape y).1.1.lead] at eq
  exact (List.find?_eq_none.mp miss (ascii d, String.mk [c,d]) (rest_mem.mpr ⟨d, pair, rfl, rfl⟩))
    (beq_iff_eq.mpr eq.symm)

private theorem triple_test (h : Suffix s i (c :: d :: cs)) (pair : (c,d) ∈ doubles) :
    ((String.mk [c,d] == "<<" || String.mk [c,d] == ">>") && byteAt s (i+2) == ascii '%') ↔
      shift c ∧ d = c ∧ cs.head? = some '%' := by
  have ⟨a,b⟩ := pair_shape pair
  have after := (h.forward (single_shape a).1.1).forward (single_shape b).1.1
  have mark := after.head_eq (c := '%') (by decide) (by decide)
  change (byteAt s (i+2) = ascii '%' ↔ _) at mark
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, mark, shift]
  change ((String.mk [c,d] = String.mk ['<','<'] ∨ String.mk [c,d] = String.mk ['>','>']) ∧ _) ↔ _
  simp only [String.mk.injEq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), tail⟩ <;> simp_all
  · rintro ⟨(rfl | rfl), rfl, tail⟩ <;> simp_all

private theorem inclusive_test (h : Suffix s i (c :: d :: cs)) (pair : (c,d) ∈ doubles) :
    (String.mk [c,d] == ".." && byteAt s (i+2) == ascii '=') ↔
      c = '.' ∧ d = '.' ∧ cs.head? = some '=' := by
  have ⟨a,b⟩ := pair_shape pair
  have after := (h.forward (single_shape a).1.1).forward (single_shape b).1.1
  have mark := after.head_eq (c := '=') (by decide) (by decide)
  change (byteAt s (i+2) = ascii '=' ↔ _) at mark
  simp only [Bool.and_eq_true, beq_iff_eq, mark]
  change (String.mk [c,d] = String.mk ['.','.'] ∧ _) ↔ _
  simp only [String.mk.injEq, List.cons.injEq, and_true, and_assoc]

private theorem single_longest (single : c ∈ singles ∨ extra mode c)
    (no : ∀ d ds, cs = d :: ds → (c,d) ∉ doubles) :
    Longest (Punctuation mode) (c :: cs) [c] cs := by
  refine ⟨rfl, .one single, ?_⟩
  intro w r eq good
  cases good with
  | one _ => exact Nat.le_refl _
  | two pair =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact (no _ _ tail pair).elim
  | three shift =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact (no _ _ tail (shift_pair shift)).elim
  | inclusive =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact (no _ _ tail (by decide)).elim

private theorem pair_longest (pair : (c,d) ∈ doubles) (no : ¬(shift c ∧ d = c ∧ cs.head? = some '%'))
    (exclusive : ¬(c = '.' ∧ d = '.' ∧ cs.head? = some '=')) :
    Longest (Punctuation mode) (c :: d :: cs) [c,d] cs := by
  refine ⟨rfl, .two pair, ?_⟩
  intro w r eq good
  cases good with
  | one _ | two _ => simp
  | three shift =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj tail
    exact (no ⟨shift, rfl, rfl⟩).elim
  | inclusive =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj tail
    exact (exclusive ⟨rfl, rfl, rfl⟩).elim

private theorem triple_longest (hit : shift c) : Longest (Punctuation mode) (c :: c :: '%' :: cs) [c,c,'%'] cs :=
  ⟨rfl, .three hit, by intros; rename_i valid; cases valid <;> simp⟩

private theorem missing (no : c ∉ singles) (normal : ¬extra mode c) : Missing (Punctuation mode) (c :: cs) := by
  rintro (_ | ⟨x,xs⟩) _ eq good
  · cases good
  · obtain ⟨rfl, _⟩ := List.cons.inj eq
    exact good.begins.elim no normal

/-- Either there is a longest spelling and the production result records
    it with its correct byte offset, or the reader returns its empty sentinel
    and no spelling in this class matches the input. -/
def Tested (form : Spelling) (source : List Char) (result : Offset pos × String) :=
  Recognized form source result ∨ (result.2 = "" ∧ Missing form source)

private theorem punct_longest (h : Suffix s pos (c :: cs)) (normal : ¬extra mode c) :
    let pair := punctuation (lead c) (byteAt s (pos+1)) (byteAt s (pos+2))
    Tested (Punctuation mode) (c :: cs) ((Offset.first pos).add pair.1, pair.2) := by
  unfold punctuation
  dsimp only
  rw [lookup]
  cases found : (rest (lead c)).find? (·.1 == byteAt s (pos+1)) with
  | none =>
    simp only [found, first_scalar]
    split
    · rename_i m
      have no (d ds) (eq : cs = d :: ds) := no_pair (eq ▸ h) found
      refine .inl ⟨_, _, single_longest (.inl m) no, ?_, rfl⟩
      simp [Offset.first, Offset.add, (single_shape m).1.1.size]
    · rename_i m
      exact .inr ⟨rfl, missing m normal⟩
  | some val =>
    obtain ⟨code,text⟩ := val
    obtain ⟨d, ds, rfl, pair, rfl⟩ := pair_of_hit h found
    simp only [found, inclusive_test h pair, triple_test h pair]
    split
    · rename_i inclusive
      obtain ⟨rfl, rfl, front⟩ := inclusive
      cases ds with
      | nil => contradiction
      | cons p ps =>
        cases Option.some.inj front
        have longest : Longest (Punctuation mode) ('.' :: '.' :: '=' :: ps) ['.','.','='] ps :=
          ⟨rfl, .inclusive, by intros; rename_i valid; cases valid <;> simp⟩
        exact .inl ⟨_, _, longest, rfl, rfl⟩
    rename_i exclusive
    split
    · rename_i three
      obtain ⟨sh, rfl, front⟩ := three
      cases ds with
      | nil => contradiction
      | cons p ps =>
        cases Option.some.inj front
        refine .inl ⟨_, _, triple_longest sh, ?_, ?_⟩ <;> rcases sh with rfl | rfl <;> rfl
    · rename_i no
      refine .inl ⟨_, _, pair_longest pair no exclusive, ?_, rfl⟩
      have ⟨a,b⟩ := pair_shape pair
      simp [Offset.add, Offset.first, (single_shape a).1.1.size, (single_shape b).1.1.size]

/-- Punctuation uses the longest applicable prefix among all single and
    double marks, the two wrapping shifts and the inclusive delimiter. -/
theorem punctuation_longest (h : Suffix s pos (c :: cs)) (noName : ¬Lexical.Initial c) (noDigit : ¬Digit false c) :
    Tested (Punctuation mode) (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  rw [h.getByte, word]
  dsimp only
  rw [if_neg (fun g => noName ((lead_letter _).mp g)), if_neg (fun g => noDigit ((lead_digit _).mp g))]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, lead_eq (d := '$') (by decide), lead_eq (d := '~') (by decide)]
  split
  · rename_i special
    have ⟨plain, absent⟩ := extra_shape special
    have no (d ds) (_ : cs = d :: ds) (pair : (c,d) ∈ doubles) := absent (pair_shape pair).1
    apply Or.inl
    apply Longest.recognized (single_longest (.inr special) no) h
    simp [plain.1.size, Offset.first]
  · rename_i normal
    exact punct_longest h normal

end ViveProofs.Grammar.Lexer
