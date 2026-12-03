-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Reader
import ViveProofs.Grammar.Layout.Erasure
import ViveProofs.Grammar.Layout.Table
import ViveProofs.Grammar.Lexical

/-! Token classes for the logical grammar. The located source tokens come
from `lexMixed`, with virtual layout tokens justified by `Layout.Valid`.
The compiler expands statements and families before lowering their bodies.
The layout proof concerns the authored positions before those expansions. -/

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

/-- Markers match only their designated EBNF token class. -/
def vocabulary : Vocabulary Token where
  literal s t := !marker t && Lexical.vocabulary.literal s t
  token kind t := match kind with
    | "NEWLINE" => t.text == "<newline>"
    | "INDENT" => t.text == "<indent>"
    | "DEDENT" => t.text == "<dedent>"
    | _ => !marker t && Lexical.vocabulary.token kind t

/-- A dedent removes exactly the columns above the destination and
    retains the entire enclosing stack from the matched column onward. -/
theorem Dedents.columns (h : Dedents col levels k next) :
    ∃ higher below, levels = higher ++ col :: below ∧ next = col :: below ∧
      higher.length = k ∧ ∀ n ∈ higher, col < n := by
  induction h with
  | here => exact ⟨[], _, rfl, rfl, rfl, by simp⟩
  | @pop n tail k out above rest ih =>
    obtain ⟨higher, below, full, remaining, length, deeper⟩ := ih
    exact ⟨n :: higher, below, by simp [full], remaining, by simp [length], by simpa using And.intro above deeper⟩

/-- The top level is always the authored column of the line's first token. -/
theorem Shift.aligned (h : Shift t levels marks next) : next.head? = some t.column := by
  cases h with
  | deeper => rfl
  | align d =>
    obtain ⟨_, _, _, eq, _⟩ := d.columns
    rw [eq]
    rfl

/-- The position stream determines an unambiguous sequence of layout tokens. -/
theorem Valid.unique (first : Valid raw ts) (second : Valid raw ys) : ts = ys :=
  Except.ok.inj ((read_iff.mpr first).symm.trans (read_iff.mpr second))

end ViveProofs.Grammar.Layout
