-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexical
import ViveProofs.Grammar.Lexer.Decimal

/-! A local check on the grammar certifies that every finite derivation
    of a named production preserves brace depth. Sequences propagate
    depth, choices agree on their exit depth, and repetition preserves
    its incoming depth. References are justified by induction on the
    derivation, including mutually recursive productions. -/
namespace ViveProofs.Grammar.Delimiters
open Vive.Surface (Token)
open Lexical (vocabulary)

def step (n : Nat) (s : String) := if s == "{" then n+1 else if s == "}" then n-1 else n

def walk (xs : List Token) (depth : Nat) := xs.foldl (fun d t => step d t.text) depth

def effect (depth : Nat) : Rule → Option Nat
  | .literal s => if s == "}" && depth == 0 then none else some (step depth s)
  | .token _ | .ref _ => some depth
  | .seq a b => (effect depth a).bind (fun d => effect d b)
  | .alt a b =>
    let x := effect depth a
    if x == effect depth b then x else none
  | .optional a | .many a => if effect depth a == some depth then some depth else none

def balanced (g : Rules) := g.all (fun p => effect 0 p.2 == some 0)

private theorem balanced_ref (safe : balanced g) (hit : g.lookup name = some body) : effect 0 body = some 0 := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact beq_iff_eq.mp (List.all_eq_true.mp safe (name,body) (by simp [eq]))

private def possible (raw : String) :=
  Vive.Surface.validName raw || raw.front.isDigit || Lexical.floating raw || Lexical.stringLiteral raw ||
    ByteLiterals.byteString raw || (Vive.Core.ByteLiterals.decode ("b" ++ raw.drop 2)).isOk ||
    Lexical.physicalName raw || Vive.Core.Foreign.isCBase raw || Lexical.fragmentWord raw

private theorem classification (valid : vocabulary.token kind t) : possible t.text := by
  simp only [vocabulary] at valid
  split at valid <;> try simp [possible,valid]
  · have num := (Lexical.int_iff t).mp valid
    cases e : t.text.toList with
    | nil => rw [e] at num; cases num; contradiction
    | cons c cs =>
      rw [e] at num
      have first : c.isDigit := by simpa [Char.isDigit,Lexer.Digit] using num.first
      have spelling : t.text = String.mk (c::cs) := congrArg String.mk e
      have digit : t.text.front.isDigit := by rw [spelling]; exact first
      simp [digit]
  · by_cases digit : t.text.front.isDigit
    · simp [digit]
    · simp [Vive.Core.wordLiteral?,digit,pure,Except.pure] at valid
  · simp [(Bool.and_eq_true_iff.mp valid).2]
  · have name : Lexical.physicalName t.text := (Lexical.core_name_iff t).mpr (Lexical.physical_member ((Lexical.group_name_iff t).mp valid).1)
    simp [name]
  · have name : Lexical.physicalName t.text := (Lexical.core_name_iff t).mpr (Lexical.physical_member ((Lexical.group_tail_iff t).mp valid).1)
    simp [name]
  · contradiction

theorem lexical_eof (valid : vocabulary.token kind t) : t.text ≠ "<eof>" := by
  intro eq
  have := classification valid
  rw [eq] at this
  exact (by decide : ¬possible "<eof>") this

private theorem lexical_left (valid : vocabulary.token kind t) : t.text ≠ "{" := by
  intro eq
  have := classification valid
  rw [eq] at this
  exact (by decide : ¬possible "{") this

private theorem lexical_right (valid : vocabulary.token kind t) : t.text ≠ "}" := by
  intro eq
  have := classification valid
  rw [eq] at this
  exact (by decide : ¬possible "}") this

private theorem shift (ok : effect n (.literal s) = some k) : step (d+n) s = d+k := by
  unfold effect at ok
  split at ok
  · cases ok
  · rename_i h
    cases ok
    unfold step
    split
    · omega
    · split
      · rename_i right
        simp [right] at h
        omega
      · rfl

theorem walk_effect (safe : balanced g) (derives : Derives g vocabulary r xs) (ok : effect n r = some k) (d : Nat) :
    walk xs (d+n) = d+k := by
  induction derives generalizing n k d with
  | literal h =>
    simpa [walk,beq_iff_eq.mp h] using shift (d := d) ok
  | token h =>
    cases ok
    simp [walk,step,lexical_left h,lexical_right h]
  | ref hit _ ih =>
    cases ok
    simpa using ih (balanced_ref safe hit) (d+n)
  | seq _ _ first second =>
    obtain ⟨q,a,b⟩ := Option.bind_eq_some.mp ok
    simpa only [walk,List.foldl_append] using (congrArg _ (first a d)).trans (second b d)
  | left _ ih =>
    simp [effect] at ok
    exact ih ok.2 d
  | right _ ih =>
    simp [effect] at ok
    exact ih (ok.1.symm.trans ok.2) d
  | absent | nil =>
    simp [effect] at ok
    simp [walk,ok.2]
  | present _ ih =>
    simp [effect] at ok
    exact ih (ok.2 ▸ ok.1) d
  | more _ _ first second =>
    have mid := ok
    simp [effect] at mid
    have eq := (first mid.1 d)
    simpa only [walk,List.foldl_append] using (congrArg _ eq).trans (second ok d)

theorem walk_ref (safe : balanced g) (h : Derives g vocabulary (.ref name) xs) (d : Nat) :
    walk xs d = d := by simpa using walk_effect safe h (n := 0) rfl d

end ViveProofs.Grammar.Delimiters
