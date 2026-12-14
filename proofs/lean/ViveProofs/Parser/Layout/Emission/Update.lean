-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Output
import ViveProofs.Parser.Priority
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Shapes

/-! The logical update uses a place as its destination and an operator from the
    numeric precedence classes. Check both against any EBNF edition. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface

namespace Update
open Grammar (Rules Rule Derives DeclaredWords)
open Grammar.Lexical (vocabulary)
open Grammar.Rule (ref literal alt)
local infixr:60 " ⋅ " => Rule.seq

def destination := ref "frame-place"
def shape := destination ⋅ alt (ref "numeric-op") (ref "template-keyword") ⋅ literal "=" ⋅ ref "logical-value"
def line := ref "logical-update" ⋅ Rule.token "NEWLINE"

def Declared (g : Rules) :=
  DeclaredWords g "numeric-op" updates ∧ g.lookup "logical-update" = some shape ∧
    Grammar.grants g "logical-line" line ∧ Grammar.grants g "frame-place" (Rule.token "CORE-NAME") ∧
    g.lookup "template-keyword" = some (Rule.many (.token "KEYWORD-PART") ⋅ Rule.token "KEYWORD-END")

instance : Decidable (Declared g) := by unfold Declared; infer_instance

def Sentence (g : Rules) (xs : List Token) :=
  ∃ dest op eq rhs, Derives g vocabulary destination dest ∧ op.text ∈ updates ∧ eq.text = "=" ∧
    Derives g vocabulary (ref "logical-value") rhs ∧ xs = dest ++ op :: eq :: rhs

theorem Declared.operator (h : Declared g) :
    Derives g vocabulary (ref "numeric-op") [t] ↔ t.text ∈ updates := by simp [h.1.derives]

/-- An expanded update has no template tokens. -/
private theorem numeric (h : Declared g)
    (d : Derives g vocabulary (alt (ref "numeric-op") (ref "template-keyword")) xs) :
    Derives g vocabulary (ref "numeric-op") xs := by
  cases d with
  | left n => exact n
  | right w =>
    cases w with
    | ref loaded rhs =>
      cases Option.some.inj (loaded.symm.trans h.2.2.2.2)
      cases rhs with
      | seq _ last => cases last with
        | token allowed => simp [vocabulary] at allowed

theorem Declared.syntax_iff (h : Declared g) : Derives g vocabulary (ref "logical-update") xs ↔ Sentence g xs := by
  constructor
  · intro d
    cases d with
    | ref loaded rhs =>
      cases Option.some.inj (loaded.symm.trans h.2.1)
      cases rhs with
      | seq dest rest =>
        cases rest with
        | seq op more =>
          obtain ⟨w,rfl,word⟩ := h.1.derives.mp (numeric h op)
          cases more with
          | seq eq value =>
            cases eq with
            | literal mark => exact ⟨_,_,_,_,dest,word,beq_iff_eq.mp mark,value,rfl⟩
  · rintro ⟨dest,op,eq,rhs,first,word,mark,value,rfl⟩
    exact .ref h.2.1 (.seq first (.seq (.left (h.operator.mpr word)) (.seq (.literal (beq_iff_eq.mpr mark)) value)))

theorem Declared.logical_line (h : Declared g) {v : Grammar.Vocabulary α}
    (update : Derives g v (ref "logical-update") xs) (lf : v.token "NEWLINE" t) :
    Derives g v (ref "logical-line") (xs ++ [t]) := Grammar.grants_sound h.2.2.1 v (.seq update (.token lf))

private theorem split (ts : Array Token) (fit : 3 ≤ ts.size) :
    ts.toList = ts[0]! :: ts[1]! :: ts[2]! :: (ts.extract 3 ts.size).toList := by
  rcases ts with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩⟩ <;> simp_all

/-- Use the selected operator and the whole right operand after any table substitution. -/
theorem Declared.normalized (h : Declared g) (raw : Compound ts i) (head : vocabulary.token "CORE-NAME" ts[0]!)
    (rhs : Derives g vocabulary (ref "logical-value") (ts.extract (i+2) ts.size).toList) :
    Derives g vocabulary (ref "logical-update") (ts[0]! :: ts[i]! :: ts[i+1]! :: (ts.extract (i+2) ts.size).toList) :=
  h.syntax_iff.mpr ⟨[ts[0]!],_,_,_,Grammar.grants_sound h.2.2.2.1 _ (.token head),raw.2.2,raw.2.1,rhs,rfl⟩

theorem Declared.compound (h : Declared g) (raw : Compound ts) (head : vocabulary.token "CORE-NAME" ts[0]!)
    (rhs : Derives g vocabulary (ref "logical-value") (ts.extract 3 ts.size).toList) :
    Derives g vocabulary (ref "logical-update") ts.toList := by
  rw [split ts raw.1]
  exact h.normalized raw head rhs

/-- A separator at a distinct source position is never removed by an update. -/
theorem written_comma (mark : ts[1]!.text = ",")
    (distinct : ts[1]!.line ≠ ts[2]!.line ∨ ts[1]!.column ≠ ts[2]!.column) :
    Frame.Logical.Layout.Line.tableUpdate ts = ts := by
  have none : ¬operatorSeparator ts := by rcases distinct with d|d <;> simp [operatorSeparator,mark,d]
  apply Array.toList_inj.mp
  simp [updated,ordinary,none]

theorem Declared.prefix_iff (h : Declared g) (dest op eq : Token) (tail : List Token) :
    Compound (dest :: op :: eq :: tail).toArray ↔ Derives g vocabulary (ref "numeric-op") [op] ∧ eq.text = "=" := by
  simp [Compound,h.operator,and_comm]

end Update

end ViveProofs.Parser.Layout.Emission
