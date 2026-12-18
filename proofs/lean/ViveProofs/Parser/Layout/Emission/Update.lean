-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import ViveProofs.Parser.Cursor
import ViveProofs.Parser.Priority
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Shapes

/-! The logical update uses a place as its destination and an operator from the
    numeric precedence classes. Check both against any EBNF edition. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface

def updates := (precedences.filter (fun row => 5 ≤ row.2)).map Prod.fst

theorem updates_iff (word : String) : word ∈ updates ↔ 5 ≤ priority word := by
  constructor
  · exact (show ∀ w ∈ updates, 5 ≤ priority w by decide +kernel) word
  · intro high
    have member := priority_mem (name:=word) (by omega)
    exact (show ∀ p ∈ precedences, 5 ≤ p.2 → p.1 ∈ updates by decide +kernel) (word,priority word) member high

def Compound (ts : Array Token) := 3 ≤ ts.size ∧ ts[2]!.text = "=" ∧ ts[1]!.text ∈ updates

namespace Update
open Grammar (Rules Rule Derives DeclaredWords)
open Grammar.Lexical (vocabulary)
open Grammar.Rule (ref literal)
local infixr:60 " ⋅ " => Rule.seq

def destination := ref "frame-place"
def shape := destination ⋅ ref "numeric-op" ⋅ literal "=" ⋅ ref "logical-value"
def line := ref "logical-update" ⋅ Rule.token "NEWLINE"

def Declared (g : Rules) :=
  DeclaredWords g "numeric-op" updates ∧ g.lookup "logical-update" = some shape ∧
    Grammar.grants g "logical-line" line ∧ Grammar.grants g "frame-place" (Rule.token "CORE-NAME")

instance : Decidable (Declared g) := by unfold Declared; infer_instance

def Sentence (g : Rules) (xs : List Token) :=
  ∃ dest op eq rhs, Derives g vocabulary destination dest ∧ op.text ∈ updates ∧ eq.text = "=" ∧
    Derives g vocabulary (ref "logical-value") rhs ∧ xs = dest ++ op :: eq :: rhs

theorem Declared.operator (h : Declared g) :
    Derives g vocabulary (ref "numeric-op") [t] ↔ t.text ∈ updates := by simp [h.1.derives]

/-- Reading an update consumes exactly the written operator and equals sign. -/
theorem Declared.assignment_iff (h : Declared g) :
    Reads Parser.assignmentOp s (some op) t ↔
      token s = op ∧ op.lexical ∧ Derives g vocabulary (ref "numeric-op") [op] ∧
        (token (advance s)).text = "=" ∧ (token (advance s)).lexical ∧ advance (advance s) = t := by
  rw [h.operator, updates_iff, ←numeric_iff]
  simp [Parser.assignmentOp, reads_bind, reads_ite, and_assoc]
  have marker : (IntegerOp.parse? "=").isSome = false := by decide +kernel
  by_cases same : token s = op
  · subst op
    by_cases eq : (token s).text = "=" <;> simp [eq,marker,and_left_comm]
  · simp [same]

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
          obtain ⟨w,rfl,word⟩ := h.1.derives.mp op
          cases more with
          | seq eq value =>
            cases eq with
            | literal mark => exact ⟨_,_,_,_,dest,word,beq_iff_eq.mp mark,value,rfl⟩
  · rintro ⟨dest,op,eq,rhs,first,word,mark,value,rfl⟩
    exact .ref h.2.1 (.seq first (.seq (h.operator.mpr word) (.seq (.literal (beq_iff_eq.mpr mark)) value)))

theorem Declared.logical_line (h : Declared g) {v : Grammar.Vocabulary α}
    (update : Derives g v (ref "logical-update") xs) (lf : v.token "NEWLINE" t) :
    Derives g v (ref "logical-line") (xs ++ [t]) := Grammar.grants_sound h.2.2.1 v (.seq update (.token lf))

private theorem split (ts : Array Token) (fit : 3 ≤ ts.size) :
    ts.toList = ts[0]! :: ts[1]! :: ts[2]! :: (ts.extract 3 ts.size).toList := by
  rcases ts with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩⟩ <;> simp_all

theorem Declared.compound (h : Declared g) (raw : Compound ts) (head : vocabulary.token "CORE-NAME" ts[0]!)
    (rhs : Derives g vocabulary (ref "logical-value") (ts.extract 3 ts.size).toList) :
    Derives g vocabulary (ref "logical-update") ts.toList := by
  rw [split ts raw.1]
  exact h.syntax_iff.mpr ⟨[ts[0]!],_,_,_,Grammar.grants_sound h.2.2.2 _ (.token head),raw.2.2,raw.2.1,rhs,rfl⟩

theorem Declared.prefix_iff (h : Declared g) (dest op eq : Token) (tail : List Token) :
    Compound (dest :: op :: eq :: tail).toArray ↔ Derives g vocabulary (ref "numeric-op") [op] ∧ eq.text = "=" := by
  simp [Compound,h.operator,and_comm]

end Update

end ViveProofs.Parser.Layout.Emission
