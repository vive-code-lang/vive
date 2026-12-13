-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Column
import ViveProofs.Parser.Arguments.Order
import ViveProofs.Parser.Logical.Certificate
import ViveProofs.Parser.Total.Diagnostics
import ViveProofs.Parser.Layout.Retained.Replay
import ViveProofs.Parser.Layout.Template.Binding
import ViveProofs.Parser.Layout.Calls.Holes
import ViveProofs.Parser.Layout.SetList
import ViveProofs.Parser.Layout.Inputs
import ViveProofs.Parser.Family.Checked
import ViveProofs.Parser.Family.Grammar.Checked
import ViveProofs.Parser.Family.Scope.Resolution
import ViveProofs.Parser.Family.Lookup.Checked
import ViveProofs.Parser.Family.Output.Source
import ViveProofs.Parser.Family.Authorship.Header
import ViveProofs.Parser.Family.Collection.Determinism
import ViveProofs.Parser.Family.Directive.File
import ViveProofs.Parser.Layout.Stack
import ViveProofs.Parser.Layout.Locations
import ViveProofs.Parser.Layout.Emission.InlineSyntax
import ViveProofs.Parser.Layout.Emission.Update
import ViveProofs.Parser.Frames.Indented
import ViveProofs.Parser.Operands

/-!
# Production Surface parsing

`forward.expression`, `forward.statement` and `forward.block` prove
that successful reads preserve the token array, source path and scope
and move the cursor forward. The `consumes_expression`, `consumes_statement`
and `consumes_block` theorems give strict progress for all raw inputs.
`Total.results` and `Total.defined` include diagnostic outcomes. In
either profile, a token array with its unique end marker and a scope
that cannot name the marker gives a defined result at every positive
expression floor and for every statement or block. The final cursor
preserves its input context on success and failure. A failed parse
carries a located diagnostic on the input path. `Total.parseBody_diagnostic`
traces the error to the scanner or the body reader.

`reference_iff` and `typeRef_iff` specify
qualified names and types with their original source locations.

`value_iff`, `statement_iff` and `block_iff` equate the ordinary
production readers with an inductive grammar over located tokens.
It determines the AST, all binary levels in S-EXPR-001, collected
calls, statement heads and the ending cursor. `parseBody_source_iff`
connects the standalone reader to the scalar scanner and the unique
final marker. `parseBody_syntax` derives the block production for the
whole sequence of scanned tokens preceding that marker.

`Logical.lexed_value_iff` includes logical ownership operators, rest
arguments, conditional values, specialized calls and membership tests.
`Applications.Candidate.balanced` fixes the angle depth of every
prefix of a specialized callee.

`expression_syntax`, `statement_syntax` and `block_syntax` project the
entire consumed segment onto its named production in any EBNF supplying
`statementShapes`. Their premises require ordinary mode, plain names
in the value scope, and the operator table and decimal spellings the
lexer guarantees. `Decimals.iff` identifies the parser’s decimal
marker with the FLOAT class at every token position.

`Logical.mixed_syntax` projects logical expressions onto the EBNF with
marked angle closers under the lexical conditions in `LexicalInput`
and an unshadowed-spawn exclusion. `Logical.value_syntax` permits a
spawned block with its own ordinary grammar derivation. `Logical.certify`
checks the lexical conditions on a standalone mixed source and returns
its scalar scan, exact AST and complete logical-value derivation.

`Layout.body_iff` characterizes both physical and inline logical
bodies. The physical case starts from the mixed scalar scan.
`Layout.Calls.place_iff` derives the exact normalization of whitespace
call operands. `Calls.preservation` keeps every original token in
order and locates each inserted delimiter at an original site.
`Layout.Template.template_iff` specifies how a static family rejoins
interpolated names. Their spellings consist of exact contiguous
token intervals on the same physical row. `Template.row_iff` then
derives each substitution and column shift under the row bindings.
`Layout.Static.expand_iff` derives the complete recursive expansion
of static directives. Its maximal indented intervals, adjusted
columns and one lexical block per selected row determine the
emitted tokens. `Layout.Marks.item` characterizes each private name
by its exact marked occurrence and preserves every other token.
`Layout.Input.outcomes` proves that preprocessing
physical and inline inputs yields a finite expansion or a located
diagnostic for the same path. `Layout.Prepared.sites` gives each token reaching
layout its original line and ordinal and bounds its translated column.
After static expansion, `Layout.Rows` describes the exact
sequence of located tokens produced by stack alignment, code-family
resolution, line emission and final closure. `Layout.Emission.emit_iff`
specifies the selected line form, exact spelling and final delimiter.
`Layout.Emission.Inline.logical_control` assembles an inline branch from
the condition and statement at the selected boundary.
`Layout.Calls.statement_iff` identifies the same boundary
when normalizing call operands before static substitution.
`Layout.Conditional.boundary_iff` locates the first outer delimiter
through nested conditional values. `Body.physical_sites` traces every
layout token to a token in the original scan. `Body.inline_sites`
does the same for the original expression in an inline header.
`Layout.inline_iff` proves the attached physical interval contains
only complete whitespace and comment spans. `extra_after_inline`
locates its first visible token on refusal, and `malformed_body`
preserves lexer diagnostics from the interval.
`Layout.Printed.opens_iff`
and `.shift` connect pending blocks with the EBNF offside rule.
`Layout.lower_iff` supplies these tokens to the production frame
lowerer with the selected header and exit names.

The `Layout.Retained.file_frame` and `package_frame` theorems
trace every framed catalog entry to its checked procedure. A window
adapter with no original body retains its projection. Other entries
identify a captured procedure header at the exact source site. A
lifted worker, including a resident buffer edit, is a helper from
elaborating that parent with the same tokens and enclosing signature.
Package lookup selects the first image publishing the name.
`Family.Directive.requested_iff` relates template preprocessing to the
visible directive that triggers it. `CoreSyntax.Comments.intervals`
locates every masked block at a maximal lexical comment in the file,
in source order. `Comments.scalar` determines the exact character
visible to template substitution at every position. `widths_agree`
preserves every physical row number and width in Unicode scalars.
`Family.header_iff` specifies the cursor after a static family
selection and the exact bound names and rows. A literal table
retains its cells in source order, including maximal dotted
symbols and qualified code members. A named code table supplies
one row per member from the selected scope. `Family.Header.width`
guarantees every row has one cell per distinct bound name.
`Family.Block.read_iff` specifies the bounded header scan, complete
consumption of its tokens, and the maximal following template body.
`Family.Body.result_iff` also identifies the first row with insufficient
indentation or the location of an empty template. `Body.authored`
locates every member at a physical row of the original source.
`Family.Declared.header_iff` and `application_iff` specify complete
reads of named family and fragment headers and their applications.
The resulting document fixes the template and context. For distinct
formal names, `Document.bindings` recovers a one-to-one association
between formal and actual positions. `Initialized.lookup` recovers the
exact spelling of a supplied operand. `completion` characterizes ordered
substitution of omitted defaults, independent of location marks.
`Family.Form.header_syntax` and `application_syntax` project the
entire consumed stream onto its maintained EBNF production under
one per-edition schema. Every argument retains its lexical class,
including the member of a qualified symbol. A scanned code reference
consists of separate tokens before substitution.
`Form.static` projects a complete selection header with an
ordinary closing bracket. `static_sentence` derives the original
single-line header syntax from the production scan and read.
`static_capture` relates that derivation to the exact interval
consumed while expanding a physical declaration.
`signature_checked` and `application_checked` give located diagnostics
for malformed inputs.
`Family.Mode.selected_iff` identifies the last pair of selection
and body indices whose substituted text sets the arithmetic mode.
`candidate_of_emission` proves the candidate search retains every
emitted directive under arbitrary bindings.
`Mode.actual_iff` recovers the last change from the production
row renderer. `Assembly.expandLine_iff` specifies its ordinary,
literal-pipe and interpolated assembly outputs and exact errors.
`Assembly.raw` keeps every register and operand in literal assembly.
For a row read from a template, `Assembly.template` and
`Rendered.mapping` give its full sequence of copies and substitutions.
`Mapping.locate` pins each changed width to its original columns.
`Family.Collection.collected_iff` specifies the whole-file discovery of
named templates as a deterministic walk. Its distinct publications
retain source order and disjoint intervals. `Collection.lookup_iff`
recovers the exact definition and preceding arithmetic state from
an environment lookup. `Origin.header` supplies the maintained
EBNF derivation, `Origin.member` gives the authored line position,
and `Origin.render_iff` connects each row to the source-column map.
Malformed files yield located diagnostics.
`Family.Scope.resolved_iff` specifies template visibility for a
captured module. Its local definition takes precedence, followed
by the last provider supplying the name in the retained direct
dependency list. `Resolved.authored` recovers the source file and
collection walk from the winning lookup.
`Family.Output.selected_iff` and `named_iff` specify the exact
rows added to the emitted source. `Selection.source` identifies
the table and body indices at each output position. `Named.provider`
locates every copied member in its selected file. `following` and
`restored` prove the emitted arithmetic matches the state tracked
by collection, including restoration after an imported instance.
`Family.Lookup.expand_iff` gives the exact code vocabulary block,
search keys, standard template and ordered rows emitted for a lookup.
`keys_iff` proves the labels come from numbered UTF-8 names or the
specified byte column, including decoding, order and uniqueness.
`certified_iff` pairs successful source preparation with a certificate
of the selected procedure. `Built.hit_iff` and `Built.refuses_iff`
characterize its reference result on every input by membership among
the byte and tag pairs supplied to table generation.
`Family.Pass.prepare_iff` and `refused_iff` specify the declaration
pass for a complete source file. Its unique event sequence covers
the masked input in disjoint intervals. Each input row has exactly
one covering event, and every output row is located by its event
and offset. `Document.provider` identifies the original declaration
and mapped rows of an imported instance. `ordinal` locates a static
selection in its table and template. `worker` connects a lookup event
to a selected worker with the same captured vocabulary.
`Family.Fragment.collect_iff` relates the compiler's fragment traversal
to the leaves and block placements of a recursive forest. Each descent
consumes an unused template name. `outcome` proves a finite forest or
refusal for any initial stack, including recursive calls. `collect_failed`
characterizes its exact diagnostic. `read_iff` and `read_failed` cover
masked source rows. `Family.Expansion.source_iff`, `original_iff`
and `error_iff` specify every result of `Vive.Source.expandFrame`
for any imported code catalog. Tracing a physical line requires
members and source cells that fit on one line.
`Lines.Projection.declarationCodes` proves this for every expansion
and the final catalog when the external rows meet that condition.
Each saved expansion retains its original text, template scope and
the lexical catalog available to that file at the time.
The declaration events and recursive trees determine the unique
sequence of emitted rows, its joined text and all origin entries.
Any invocation left among those rows came from a masked source line.
`Expansion.addresses_iff` follows each output ordinal through its
declaration event and nested fragment calls to its stored origin.
`Reached.unique` distinguishes occurrences, including identical
text from different calls. `Fragment.Chain.depth` bounds the path
by the number of unused definitions. `Edge.grammar` and
`Authored.grammar` yield EBNF witnesses for the selected call and
definition, with a source-column map for the chosen child.
`Family.Loader.bound` distinguishes a reused cache from a fresh
header plan. `prepared` identifies the last provider read for a
path. If a private expression has an inferred result, `updated`
tracks every existing header through the dependency retries.
`Updated.header` finds the original header and a chain of
successful result inferences. `Retyped.point` preserves its file,
line and column. `Updated.complete` proves that a frame with no
pending inferences is unchanged. `published` and `lexical` give
the exact template view of each caller.
For a loader using source templates and codes, `imported_iff`
explains the selected names using the first lexical name table.
`loaded_iff` and `loaded_row` trace freshly installed sites and
rows to the files and columns that supplied them. The input must
be unbound or already carry the family inventory of its retained
texts (`SourceBacked`). Each `Stored` frame supplies the proof
that the catalog used during expansion has single-line rows.
`Captured.authored` identifies the exact indexed LF-delimited source
interval. `AuthoredAt.step` shows that a forward loader with the same
header and expansion sites uses the tokens in the retained catalog.
The last visible arithmetic and namespace directives determine
its exit metadata. `AuthoredAt.lower` reuses that metadata during
forward lowering in the same ambient scope.
-/
