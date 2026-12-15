-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Read
import ViveProofs.Text.Split
import ViveProofs.CoreSyntax.Header.Clauses

/-! Read the two EBNF blocks in core/spec/SPEC.md together. The
    ordinary and typed-storage sections share the document vocabulary.
    The result includes all productions in their written order. -/
namespace ViveProofs.CoreSyntax.Ebnf

def dialect : Grammar.Dialect := {
  root := "document"
  classes := ["NAME","SYMBOL","NL","NAT","TYPE","TYPE-ARG","LAYOUT-TYPE","PATH","MODULE","PUBSTATE","TXNSTATE",
    "DECIMAL-WORD","PERMIT-SEGMENT","CUT-CAPABILITY","GENERIC-NAME","C-SYMBOL","ABI-SCHEMA",
    "ROLE-HEADER","TYPED-SLOTS","LOCAL-SLOTS","GROUPED-SLOTS","LIVE-NAMES","LABEL","WORD-LITERAL","TABLE-WORD",
    "OPERAND-NAME","CORE-NAME","FIELD-PATH","FIELD-REF","LOAN-ROOT","BYTE-EXTENT","NEGATIVE-DECIMAL",
    "BE-QUOTED-BYTES","QUOTED-BYTES","X86-FEATURE","ARM-FEATURE","ASM-NAME","ASM-CLOBBER","ASM-TEXT","TARGET-MACRO"]
}

private def opening := "```ebnf"
private def closing := "```"

def extract : Bool → List String → Except String (List String)
  | false, [] => .ok []
  | true, [] => .error "unterminated EBNF fence in the Core reference"
  | false, ln :: tail => extract (ln.trimRight == opening) tail
  | true, ln :: tail => do
    if ln.trimRight == closing then return ← extract false tail
    return ln :: (← extract true tail)

/-- The contents of column-zero EBNF fences. Trailing whitespace on
    a fence includes a possible carriage return. Body lines are retained
    verbatim and surrounding reference prose contributes no tokens. -/
inductive Sections : Bool → List String → List String → Prop where
  | eof : Sections false [] []
  | open_ (mark : ln.trimRight = opening) (tail : Sections true xs ys) : Sections false (ln :: xs) ys
  | prose (other : ln.trimRight ≠ opening) (tail : Sections false xs ys) : Sections false (ln :: xs) ys
  | close (mark : ln.trimRight = closing) (tail : Sections false xs ys) : Sections true (ln :: xs) ys
  | line (other : ln.trimRight ≠ closing) (tail : Sections true xs ys) : Sections true (ln :: xs) (ln :: ys)

private theorem Sections.read (h : Sections mode xs ys) : extract mode xs = .ok ys := by
  induction h with
  | eof => rfl
  | prose other _ ih => simpa [extract,beq_eq_false_iff_ne.mpr other]
  | open_ mark _ ih | close mark _ ih | line mark _ ih =>
    simp [extract,mark,ih,bind,Except.bind,pure,Except.pure]

theorem extract_iff : extract mode xs = .ok ys ↔ Sections mode xs ys := by
  refine ⟨?_,Sections.read⟩
  intro read
  induction xs generalizing mode ys with
  | nil => cases mode <;> cases read; exact .eof
  | cons line xs ih =>
    cases mode with
    | false =>
      rw [extract] at read
      by_cases mark : line.trimRight = opening
      · exact .open_ mark (ih (by simpa [mark] using read))
      · exact .prose mark (ih (by simpa [beq_eq_false_iff_ne.mpr mark] using read))
    | true =>
      simp only [extract,beq_iff_eq,pure_bind,bind_pure] at read
      split at read
      · rename_i mark
        exact .close mark (ih read)
      · rename_i mark
        obtain ⟨_,body,eq⟩ := Header.bind_iff.mp read
        cases eq
        exact .line mark (ih body)

def read (markdown : String) : Except String Grammar.Rules := do
  let lines ← extract false (markdown.splitOn "\n")
  Grammar.read (String.intercalate "\n" lines) dialect

structure Document (markdown : String) (rules : Grammar.Rules) : Prop where
  closed : Grammar.Closed rules dialect
  text : ∃ lines body tokens, Text.Delimited '\n' markdown.toList lines ∧ Sections false lines body ∧
    Grammar.Notation.scan (String.intercalate "\n" body) = .ok tokens ∧ Grammar.Notation.Productions tokens rules dialect

theorem read_iff : read reference = .ok rules ↔ Document reference rules := by
  rw [read,Header.bind_iff]
  simp only [extract_iff,Grammar.read_iff]
  constructor
  · rintro ⟨_,selected,closed,ts,scanned,forms⟩
    exact ⟨closed,_,_,ts,(Text.splitOn_iff _ _).mp rfl,selected,scanned,forms⟩
  · rintro ⟨closed,_,_,ts,lines,sel,scan,forms⟩
    have eq : reference.splitOn "\n" = _ := (Text.splitOn_iff reference '\n').mpr lines
    rw [eq]
    exact ⟨_,sel,closed,ts,scan,forms⟩

end ViveProofs.CoreSyntax.Ebnf
