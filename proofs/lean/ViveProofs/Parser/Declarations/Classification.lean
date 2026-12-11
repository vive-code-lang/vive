-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Checked
import ViveProofs.Parser.Declarations.Graph

/-! Every physical procedure encountered by the value reader starts
    at a boundary detected by the head scan. The header establishes a
    boundary after its semicolon. Validated imports and declarations
    preserve brace depth and finish at a closing brace or semicolon.
    In a graph unit without a place companion the scan excludes every
    such procedure, so every declaration has a value tree. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Token readGraphUnit)
open Grammar.Lexer (ParserInput)
open Grammar.Delimiters (ends mark)
open Operations (Validated ValidatedAt)

private theorem Item.unframed (read : Item parserBodies path role s d t) (ready : Ready s)
    (marked : Terminated s.tokens) (absent : ¬Grammar.Lexer.Fallback s.tokens false) : Unframed d.value := by
  obtain ⟨vis,body⟩ := read
  cases body with
  | frame proc _ => exact (absent (ready.proc marked vis proc)).elim
  | implementation _ p => cases p; trivial
  | nominal _ _ r => exact r.unframed
  | projection _ p => cases p; trivial
  | callable _ _ c => exact c.unframed

private theorem Items.unframed (read : Items parserBodies path .source s ds t)
    (ready : Ready s) (marked : Terminated s.tokens) (absent : ¬Grammar.Lexer.Fallback s.tokens false)
    (names : PlainNames s) (mode : s.logicalFrame = false) (blocks : Blocks g s)
    (valid : ∀ d ∈ ds, ValidatedAt path d) (ok : ProgramRules g) : WithoutFrames ds := by
  induction read with
  | stop => simp [WithoutFrames]
  | next _ item _ ih =>
    obtain ⟨ops,others⟩ := List.forall_mem_cons.mp valid
    have plain := item.unframed ready marked absent
    have span := item.span plain
    have decl := item.checked plain ops ok marked blocks names mode
    have next := ready.after decl ok.boundaries.braces ok.boundaries.items ok.sentinel marked
    exact List.forall_mem_cons.mpr ⟨plain,ih next (span.tokens.symm ▸ marked)
      (span.tokens.symm ▸ absent) (names.span span) (span.logical.trans mode) (blocks.at_ span) others⟩

private theorem Imports.ready (read : Imports s xs t) (ready : Ready s)
    (marked : Terminated s.tokens) (names : PlainNames s) (ok : ProgramRules g) : Ready t := by
  have forms := program_decls ok.shapes
  induction read with
  | stop => exact ready
  | next _ x _ ih =>
    have decl := x.syntax (decl_rules forms).2.1 (decl_types forms) names
    have after := ready.after decl ok.boundaries.braces ok.boundaries.imports ok.sentinel marked
    exact ih after (x.span.tokens.symm ▸ marked) (names.span x.span)

private theorem Ready.record (h : Ready s) : Ready (recordCalls role imps s) := by
  unfold recordCalls
  split
  · exact ⟨h.inside,h.boundary⟩
  · exact h

theorem ModuleForm.unframed (read : ModuleForm parserBodies path .source (start path ts) m t)
    (input : ParserInput path text false ts) (absent : ¬Grammar.Lexer.Fallback ts false)
    (ops : Validated path m) (ok : ProgramRules g) : WithoutFrames m.declarations.toList := by
  have marked := terminated input
  have names : PlainNames (start path ts) := start_plain
  have forms := program_decls ok.shapes
  obtain ⟨kw,n,semi,deps,items,_⟩ := read
  have header := (Span.advance.trans n.span.1).trans .advance
  have head := (Syntax.literal kw).seq ((n.grammar (decl_types forms) names.advance).seq (Syntax.literal semi))
  have first := ready_of head ok.boundaries.braces (n := 0) (by simp [ends,mark]) rfl
    ok.sentinel rfl marked marked.nonempty rfl
  have after := deps.ready first (header.tokens.symm ▸ marked) (names.span header) ok
  rename_i imps ds _
  have before := (header.trans deps.span).trans (recordCalls_span (role := .source) (imports := imps))
  apply items.unframed after.record (before.tokens.symm ▸ marked) (before.tokens.symm ▸ absent)
    (names.span before) (before.logical.trans rfl) (Blocks.at_ (source_blocks ok input) before) _ ok
  exact fun d mem => ops d (Array.mem_toList.mp mem)

theorem validated_graph (read : readGraphUnit path text file = .ok (m,none))
    (ops : Validated path m) (ok : ProgramRules g) :
    GraphValue path text m ∧ Grammar.Lexer.Syntax g "program" path text .value := by
  obtain ⟨_,ts,lexed,no,parsed⟩ := graph_value_iff.mp read
  obtain ⟨tokens,t,chosen,form⟩ := parseModule_iff.mp parsed
  cases Except.ok.inj (chosen.symm.trans (tokens_of_lex lexed))
  have plain := form.unframed (Grammar.Lexer.valueTokens_iff.mp chosen) (fun h => no h.typed) ops ok
  exact ⟨graph_tree_iff.mp ⟨read,plain⟩,by
    simpa [readerProfile,lexed] using (parseModule_tree_iff.mp ⟨parsed,plain⟩).checked ops ok⟩

end ViveProofs.Parser.Declarations
