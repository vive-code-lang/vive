-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Discover
import ViveProofs.CoreSyntax.Import.Nominals
import ViveProofs.CoreSyntax.Comments.Spans
import ViveProofs.CoreSyntax.File.Immediate.Site
import ViveProofs.CoreSyntax.File.Label
import ViveProofs.CoreSyntax.File.Names.Position
import ViveProofs.CoreSyntax.Types.Rendering
import ViveProofs.CoreSyntax.Preamble.Format
import ViveProofs.CoreSyntax.Linked.Physical
import ViveProofs.CoreSyntax.Linked.Vacancy
import ViveProofs.CoreSyntax.Layouts.Inference.Annotation
import ViveProofs.CoreSyntax.Linked.Authority
import ViveProofs.CoreSyntax.Protocol.Resolve
import ViveProofs.CoreSyntax.Linked.LibraryOrigin
import ViveProofs.CoreSyntax.Layouts.Cuts
import ViveProofs.CoreSyntax.Protocol.Cut
import ViveProofs.CoreSyntax.Linked.FileWorker
import ViveProofs.CoreSyntax.Policy.Inheritance
import ViveProofs.CoreSyntax.Policy.Origin.Original
import ViveProofs.CoreSyntax.Policy.Transport.Payload
import ViveProofs.CoreSyntax.Policy.Binding.Compiler
import ViveProofs.CoreSyntax.Policy.Binding.Operands
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Published
import ViveProofs.CoreSyntax.Policy.Families.Compiler
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Provenance
import ViveProofs.CoreSyntax.Policy.Children.Lowering
import ViveProofs.CoreSyntax.Policy.Children.Wrappers
import ViveProofs.CoreSyntax.Policy.Children.Implicit
import ViveProofs.CoreSyntax.Layouts.Regions
import ViveProofs.CoreSyntax.Frame.Cut
import ViveProofs.CoreSyntax.Frame.Original
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Body.Internal
import ViveProofs.CoreSyntax.Call.Normalize
import ViveProofs.CoreSyntax.Call.Reify
import ViveProofs.CoreSyntax.Refusal.Graph
import ViveProofs.CoreSyntax.Ebnf.Original.Snapshot
import ViveProofs.CoreSyntax.Ebnf.Provider.Reference
import ViveProofs.CoreSyntax.Ebnf.Assembly.Reference
import ViveProofs.CoreSyntax.StorageOp
import ViveProofs.CoreSyntax.Composition.Prepared
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Retained
import ViveProofs.CoreSyntax.Call.GroupTransfer
import ViveProofs.CoreSyntax.Dispatch.Selection.Compiler
import ViveProofs.CoreSyntax.Ebnf.Invocation.Indexed
import ViveProofs.CoreSyntax.Ebnf.Invocation.Lowering
import ViveProofs.CoreSyntax.Ebnf.StorageCall
import ViveProofs.CoreSyntax.Physical

/-!
# Physical Core syntax

`Preamble.skip_spec` gives the first visible scalar suffix after maximal
comment and whitespace spans. `Preamble.name_iff` recognizes the
optional `frame` keyword, the `module` keyword, a qualified spelling
and the semicolon. `Preamble.framed_iff`, `scalar_iff` and `physical_iff`
describe source dispatch, including the complete mixed scan and its
declaration heads. `Grammar.Lexer.placeDeclaration_iff` characterizes
these heads, including physical record markers and type evidence
before the first closing brace. `hasPlaceHead_iff` locates one at
a top-level declaration boundary. `Preamble.physical_parse` selects the two-pass Core
reader from that lexical grammar.

`Import.list_iff` and `Import.member_iff` derive the full dependency
list or one import from its authored physical row, with path syntax,
alias and visibility. `Import.ordered_batches` proves strictly increasing
line numbers between rows. `Import.group_iff` preserves stem order within
a row, and `Import.module_iff` covers pre-parsed declarations.
`Import.Decoded` uses the same JSON string reader as brace imports.
`Import.read_plain` proves that unquoted tokens are unchanged.
`Import.quoted_file` connects a successful string read to the path and
line number reported by file discovery.

`File.parseCore_complete` characterizes successful reading of any physical
Core text with any imported lexical context. `Headers.frameHeaders_iff`
and `prepareFrame_iff` recover the indexed header pass, optional family
expansion, and remapped callable origins. `Bound.logical_origin` identifies
the visible row and parameter evidence for each cached logical header.
`Prepared.ready` establishes that all cached interface endpoints are
physical cursors in the selected text. `File.parse_complete` applies the
two-pass relation when format dispatch selects the physical reader.
`File.embeddedBodies_iff` describes the same walk with token and value
body capture enabled.

`File.Immediate.site` locates every one-line declaration in the
original indexed physical rows, tracking nominal substitution and
the parsed method or foreign signature. The source file, row and
column survive the substitution. `File.Immediate.here` specializes
to standalone input. `Here.original` gives the exact UTF-8 interval,
source line and Unicode sentence producing its header words.
`Here.signature` gives the signature grammar on those original words
for a method or foreign header.
`Ebnf.Reference.original` starts at a successful `Compiler.fromSource`
on standalone physical text. Each checked nominal and each frontend
binding or byte layout has a grammar derivation over the words of
its original Unicode line. Every authored method header has both
a grouped EBNF derivation and a typed worker in the frontend with
the same declared name and parameter roles. `.readOriginal` returns
the checked program and these source facts.
`.snapshot` gives these source and grammar facts for immediate
declarations throughout the import closure checked by the default
`Compiler.fromFiles`. The predicate `File.Immediate.originalFile`
selects physical sources with an original cache and empty nominal
substitution, without a frame, brace module or file-name map
supplied in their place. `Here.index` identifies the actual entry
in `Source.Rows.all`. `.readSnapshot` returns the checked program
with the proof and retains the nominal grammar certificate for
the complete set of loaded modules.

`File.parse_iff` characterizes `Source.parse` for standalone
physical files (`File.standalone`). It relates Unicode LF boundaries and
exact line tokens to the declaration, header and body reader. `File.Document.index`
recovers every source row number and interval. `File.procedure_site`
locates each ordinary procedure’s contiguous header, body and closing
`end`. `File.Site.positions` identifies its header and all instructions
at their original line numbers. `File.procedure_named` gives the authored
site and exact nominal substitution for physical Core in any imported
scope. `File.Original.prepared` applies to a cache prepared from that
text. `File.NamedSite.original` traces every instruction at its body
index, preserving its file, line, column, label and opcode. `File.NamedSite.fault`
recovers the complete authored tokens of a literal fault.
`File.Interval.labels_iff` relates
the first expansion of a body label to its original row. Table offset expansion
uses the production table builder. `File.parseCore_iff` also handles
physical rows under an imported lexical context.

For an embedded Surface body, `Embedded.body_iff` characterizes
the module reader’s transition at each of the three tokenized openers.
`Embedded.ending_at_iff` and `Capture.interval` specify its balanced
body, source positions, trailing trivia and closing Core row. Visible
braces come from the selected production Surface lexical profile.
`Embedded.Payload.frame_group` locates the primary declaration and
its retained helpers. Each omitted helper shares the header and
instruction words of an earlier definition in the same scope.
`Comments.mayOpenBlock_iff` specifies the byte search for `/*` as
adjacent scalars. `Comments.continued_iff` counts LF boundaries within
maximal lexical spans through the last continued row. `Comments.hidden_iff`
characterizes which one-based rows the import and declaration prepasses
skip inside comments in recognized Surface regions. `Comments.spans_iff`
recovers the contiguous source span and original line number read by
private parameter inference for each visible row.
For an indented logical declaration, `Logical.indexed_iff` recovers
the exact authored body text and cursor from its row number.
`Logical.step_iff` relates the dispatch of its prepared header to
that source span, its mixed lexical tokens and offside layout, and
the declaration group returned by frame elaboration. `File.coreBodies_iff`
combines all routes in a walk over the original row indices, with
the alignment premise for externally supplied interface endpoints. `File.prepared_iff`
includes the final source remapping of a prepared expansion.

`Ebnf.FrameRules.frame_iff` characterizes the complete maintained frame
production. Its packed fields correspond exactly to the physical field
reader, and every resolved percent reference satisfies the reference
production. `Ebnf.Reference.readFrames` certifies every named frame
in a standalone physical file with the linked grammar and its schema.

`File.frame_site` records the exact authored interval, header and
clause rows of a physical frame read with nominal imports.
`Schemas.Original.member`, `exposure` and `state` locate each field,
exposure and state declaration in the original UTF-8 source.
`Schemas.parse_iff` recognizes precisely a named field with an optional
vacant, word or owner kind. `Schemas.frames_iff` characterizes the
ordered collection of named layouts from physical declarations, with
unique frame names and exact source clauses. `Collection.origin` and
`Collection.declared` relate each schema and its defining file in both
directions. `Proper.exposure` restricts exposed fields to word storage,
and `Ready.separate` identifies a differing live member between any
two distinct explicit states. `Schemas.selected_masks` shows that
these states expand to the same physical slots and different masks,
with each requested live member set at its original field ordinal. `Schemas.resolve_iff` resolves each percent reference to a unique
source frame and its full, empty or declared state. `entry_iff` and
`placed` give every physical slot its exact ordinal, brand, printed
token and live bit. `visibility` and `foreign_word` enforce visibility
by origin or word exposure. `exit_contains` requires the whole branded
layout for a grouped exit. `exit_public` excludes hidden names from
individual exits. `takes_all` covers every field in an explicit cut.
`Schemas.Groups.groups_iff` gives the complete physical signature plan
for a named-frame use. Each member keeps its type, nominal identity,
ordinal and selected live bit. Group exits list exactly their live
fields. `Groups.unspellable` excludes internal private bindings from
the physical lexer, and `Expansion.requirement` follows each original
read-only requirement to the same formal at its expanded position.
`Linked.declarations_visible` traces any source-spellable
branded parameter in a foreign ordinary worker to its exposed word
field in the original frame. The final signature supplies uniqueness
and resolves its word type in the worker’s own scope.
`declarations_imported` derives the field-spelling premise from the
physical reader with arbitrary nominal imports and an original cache.
`Linked.fromFiles_visible` carries the property for ordinary workers
in the program produced by the frontend during captured-file admission.
`Linked.fromFiles_grants` supplies the original provider text, frame
interval, literal typed field at its claimed ordinal and an expose
clause in the same interval. `Grant.positions` locates the header
and grant before the first end marker. `Diagnostics.Captured.restored_grants`
applies to restored snapshots of standalone physical texts. The guarantee refers
to the program supplied to the caller’s configuration function.
`Layouts.Cuts.region_iff` expands each frame at its actual position
inside the operand cut. `fork_iff`, `dispatch_iff`, `parallel_iff` and
`taildispatch` preserve callee and exit names outside those cuts.
`Layouts.Cuts.direct_iff` and `Layouts.Rules.direct` give the same
grouped operands and inferred call constraints to ordinary, isolated,
restricted and tail calls. `Schemas.Groups.covered` and `Linked.AuthoredWorker.references` give every
named signature group its original frame, selected state and live slots.
`Schemas.Groups.without_schemas` characterizes layout success on canonical
inputs with zero schemas by absence of group references.
`Schemas.inferred_iff` connects physical
parameter inference to layout resolution for frame-free module sets.

`Ebnf.Reference.headers` and `.loaded_headers` recover the storage
header and all three ordinary C0 clause derivations of every indexed
physical proc in an admitted original file. `Ordinary.HeaderProof.derives`
combines those clauses with a simple name and admissible body rows.
`Ebnf.Ordinary.Syntax.physical` derives a complete lexical Core procedure
from its header, admissible fields and body rows in the ordinary vocabulary.
`Ebnf.Reference.readDocument_iff` identifies the complete ordinary
`document` grammar on the original file. `Documents.lines_iff` connects
the physical LF traversal to the scalar words of every nonempty row.
`Documents.contents_iff` gives the import prefix and the ordered frame
or procedure blocks. `Source.written` retains the source spelling of
their packed words. `Imports.discovered` locates the dependency’s
original import row and `bare_iff` characterizes the relative filename
or protocol library admitted by the frontend.
`Ebnf.Reference.readProcedure` searches the actual grammar for the whole
procedure after splitting attached punctuation. `Ordinary.blocks_pack`
recovers the exact original word boundaries from those terminals.
`SystemOp.resolve_iff` and `instruction_iff` describe the slot indices,
literals, types and resolved instruction of each documented System form.
`Ebnf.SystemRules.form_iff` gives its exact lexical alternatives, including
bounded decimal bank operands and decimal/hexadecimal word operands.
`SystemRules.resolved_iff` combines that derivation with the typed reader.

`Ebnf.StorageProc.Link.procedure_iff` relates the physical header
and ordered directive and instruction rows to the complete typed
procedure. `Link.written` derives `storage-proc` using the clause
vocabulary. `Represented` keeps each physical word’s spelling as
terminals, including punctuation inside a word and multiword
signature clauses. `Reference.readStorageProcedure` recognizes a
header and body. `Composition.ProcedureBlock.original` obtains
those rows and the closing marker directly from a source interval.

`Composition.SourceAssembly.begin_` gives a first target or a
Surface fragment invocation, followed by targets, members and
invocations. `SourceAssembly.concrete_iff` identifies the exact
concrete grammar for a block free of fragment calls. Preparation
checks the emitted target sections after the production pass, so
a fragment can supply the initial target of an assembly procedure.

`Composition.SurfaceRegion.read_iff` identifies an embedded
opener, its matching brace, and the following physical end row.
`Located.step_iff` connects that interval to the production loader’s
payload and resume cursor. `Block.original` derives the complete
procedure using the paired clause vocabulary. Its two added
terminals require S0 `block` or `frame-block` derivations from
the captured code. `retained_frame` identifies the exact array
of tokens in a retained source frame and equates the grammar
query with a derivation over that array at the original line.

`StorageOp.Integer.checked_iff` and `StorageOp.Lane.checked_iff` specify
22 integer and 18 packed opcodes at the production dispatcher. The integer
relation identifies the source of the representation, each literal’s range,
the result domain and the complete list of inputs. The packed relation
selects the terminal width and both IR inputs. Their `syntax_iff` theorems
derive the corresponding grammar rules under `StorageOp.Names`.

`StorageOp.Floating.checked_iff` specifies every `fp.` instruction
with a destination, including source and target precision, the
width change in `fp.convert`, and all three inputs to `fp.fma`.
`Floating.syntax_iff` derives its complete C0 production from this
meaning and valid register names.

`StorageOp.Storage.resolve_iff`, `WordOp.resolve_iff` and
`Key.resolve_iff` specify three independent readers for every
input list. Each select records its condition and both alternatives.
Borrowed comparison requires the order property, and owned comparison
requires the key property. `Deferred.checked_iff` places these results in
the production dispatcher for all delegated names. `Deferred.syntax_iff`
adds a complete C0 derivation under valid register and field names.

`StorageOp.Buffer.resolve_iff` characterizes the 16 direct buffer
instructions with their exact typed slots, word operands and IR
constructors. `checked_iff` connects every `buffer.` opcode to the
top-level resolver, including the element permissions for bulk
transfers. `syntax_iff` derives the live grammar for each accepted
instruction when its resolved slot names are physical places.
`StorageOp.Names.ofProc` supplies this premise from a declaration.

`StorageOp.Sparse.resolve_iff` specifies all 20 indexed storage
operations. `Sparse.Ticket` requires a shared arena and a claim
with its exact element type and root. `Sparse.Resident` records
the selected record and field, their visibility, and a distinct
replacement of the instantiated field type. `Sparse.checked_iff`
relates these meanings to the top-level `slots.` resolver.
Import `ViveProofs.CoreSyntax.StorageOp.Nominals` for the
frontend admission results. `StorageOp.fields` proves that each
product field in an admitted graph has a lexical name. `Sparse.frontend_iff` uses
that result to obtain the live grammar under the slot-name premise.

`StorageOp.WordOp.primitive_iff`, `Compact.checked_iff` and
`Bytes.checked_iff` characterize the inline word, compaction,
owner, span and byte commands. The window relation specifies
the parent and child descriptors, permissions, interval and
optional indexed series. The lexical proofs recover a `Form`
under `Names`.

`StorageOp.Fields.route_iff` identifies the complete visibility-checked
member path and its emitted ordinals. `StorageOp.Object.select_iff`
relates the compiler’s projected window to matching paths in the
nominal type and physical object layout. `Object.frontend_iff` derives
the extent bound from accepted record declarations. `Object.admitted_law`
gives the storage law for every object made in that environment.

`StorageOp.Arrays.checked_iff` specifies the direct array, slice and
typed view commands. It includes descriptor mutability, source
element types, the exact `view.project` route, and the local byte
descriptor used by `slice.get`. `Arrays.lexical` obtains all projection
labels from the declared fields of source products.

`StorageOp.ReferenceOp.checked_iff` covers the direct cell and
reference operations. `ReferenceOp.read_iff` distinguishes copying
a declared place from measuring a built-in descriptor. `apart`
proves these readings disjoint for the same receiver and path.
`ReferenceOp.measure_iff` identifies the exact length or capacity
instruction selected for each descriptor type.

`StorageOp.Data.checked_iff` specifies every direct data command.
`Data.fields_iff` and `Data.variant_iff` identify the declaration,
concrete types, case ordinal, visibility, loan mode and assignment
of distinct slots. `Data.host_iff` gives the declared field and both
typed slots for a host accessor. `nominalNames` supplies all required
product, variant and host names from frontend declaration admission.

`StorageOp.Resolver.resolve_iff` is the complete characterization of
`Vive.Core.Check.resolveOp` on every word list. `Resolver.Meaning`
contains typed values, generated loans and joins, imported protocol
operations, and bank commands. It specifies the exact instruction
from the record table and operand scope. `Resolver.refused_iff` gives
the complementary failure result. `Resolver.Value.lexical` derives
the physical value grammar from every checked value under valid slot
and declaration names.

`Body.append_layout_iff` connects a layout query to the type denoted in
the declaring scope. `Decode.layout_iff` gives the checked type, measured
word and destination for `type.size` and `type.align`.

`StorageOp.Resolver.line_iff` covers every source line, prepared
call, control instruction, literal lookup and continuation. `code_iff`
lifts the specification to `Admission.Resolution.code` at every
position in a prepared body. `Resolver.Projection.blame_iff` names
the last prohibited write, update or take of a projected argument.

`StorageOp.Resolver.Value.lexical_on` needs lexical names only for
registers occurring in the input word list. Compiler-created slots
can share that scope. The `NamesOn` predicate records this restriction
and `Names.on` obtains it from global name validity.

`StorageOp.Authored.worker` proves that every slot and label in a linked
ordinary worker whose name can occur as a physical source token has a
lexical identifier. This includes locals, expanded frame parameters and
the private slots and labels introduced by calls and parallel statements.
`StorageOp.Authored.named` supplies the local operand premise for any
sentence of the Unicode grammar.

`StorageOp.Inclusion.worker` derives the paired C0 `storage-instruction`
production for every Unicode sentence that resolves directly in a linked
ordinary worker. It includes control, primitive operands, recursive views,
library operations and continuation labels. It uses the original worker
scope and a line with no attached literal table or prepared call.

`Ebnf.StorageProc.Request.form_iff` characterizes projected bank and
channel requests, including bounded decimal words and recursive view
programs. `StorageOp.Inclusion.resolved_on` accepts an operand scope
whose selected names are complete places, including field projections.

`StorageOp.Prepared.stages` recovers the actual intermediate declaration
and code from successful ordinary body resolution. `Stages.context`
transports names through dispatch, variant matching, private captures,
literal pooling, projections, calls and label relocation. `Stages.worker`
derives C0 syntax for every direct text row in the resulting prepared
body whose words are individually source-spellable, before propagation
is rewritten. Literal tables and prebound calls carry separate witnesses.

`StorageOp.Bound.fromSource` and `Bound.fromFiles` trace ordinary physical
headers through successful public compilation. For each non-family worker
without a leading exclusive child, `Bound.Observed` locates its expanded
header in the binding scope and connects the actual prepared rows to
`storage-instruction`. The witness includes the inspected worker in the
raw checked program before method decoration and literal interning.

`StorageOp.Early.primary` gives the exact result of slice lowering for
every command of the paired `storage-value` production. `Early.lexical`
characterizes the operands of `buffer.repeat`, `slice.view`, `slice.swap`,
`slice.exchange` and `slice.reverse`. `Early.required` proves these
commands need expansion before direct operation resolution. The effect
relation selects the first named child and records the replacement words,
source location and explicit element type.

For the source worker profile in `StorageOp.Original.Profile`,
`Original.initial` establishes equality of the prepared body and the
initial body, including their PCs. `Original.observed` derives the
instruction grammar on each source-spellable direct row of that initial
worker. The profile keeps value copies and per-line rewrites out of the
selected worker while allowing these in its sibling procedures. It
excludes `view.open` because its source type can require a second
instruction. `PlaceOperands.operation_cases` characterizes that
expansion. The prepared instruction retains the original location.

`StorageOp.Original.fromSource` and `Original.fromFiles` give a complete
`storage-proc` derivation for a procedure satisfying `Original.Rows` on
its original text and `Original.Parameters` on its typed formals. The
source interval includes the header, each blank or directly executable
row, optional attached labels, newlines and the closing `end`. The
profile excludes leading directives and rows requiring expansion.

`StorageOp.Form` assigns lexical roles to each typed value instruction.
`Ebnf.StorageOp.Link.form_iff` equates this catalog with the complete
`storage-value` production in the linked grammar. `Link.single` covers
each operand category, including dotted places, byte extents, signed
literals and static widths. `Reference.readStorageValue` returns both
a matching family and the corresponding derivation.

`Ebnf.LibraryRule.lower_iff` relates the maintained `library-op`
production to successful physical lowering in a scope of ordinary
slot names. `LibraryRule.resolved` derives the maintained `instruction`
production for accepted protocol operations and their continuations.
`Protocol.lower_iff` gives the exact qualified spellings, operands
and imports for all 16 standard channel, publication and transaction
operations. `Protocol.resolve_iff` proves dispatch through the actual
Core opcode reader, and `instruction_iff` includes the continuation
and physical label targets.
`Ebnf.Capability.reader_iff` identifies packed capability words
with markers accepted by the standard reader. `Capability.resolved`
provides all three boundary derivations for a linked worker.
`Ebnf.Invocation.syntax_iff` characterizes direct, restricted, isolated, tail,
fork and dynamic calls. `Invocation.Form.written` derives each original
physical command with its operand groups and continuations in order.
`Invocation.invoke`, `tail_iff` and `fork_iff` connect these shapes to
direct binding, the pair of tail returns and the two complementary
worker bindings in the frontend.
`Dispatch.parse_iff` and `expanded_iff` recover each indexed call’s
physical clauses, ordered targets, common frame and grant cut from
its expansion. `Dispatch.worker` identifies the test and typed invocation
at offsets `2*i` and `2*i+1`. `binding_iff` and `grants_only` prove slot
selection, and `tail_iff` recovers the implicit prefix of the caller’s
formals. `Invocation.indexed` links a named row to the Core grammar.
`Dispatch.Selection.fromSource_iff` and `fromFiles_iff` characterize
an additional certificate over the actual compiler result. For every
visible indexed call they recover a checked route at the original row,
with the authored tag, ordered targets and single-slot arguments. This
reader covers names that retain their spelling through elaboration.
`Layout.selected` and `missed` count the actual jump and comparisons
and preserve the complete caller state at each step. `Layout.argument`
recovers a named slot entering the worker. For an ordinary Reference
callee, `returned`, `faulted` and `forwarded` compose its execution
with the source continuations, fault unwinding and tail return.
`Ebnf.CutRule.syntax_iff` recognizes exactly a dash or a nonempty
sequence of individually packed names, frame references and
capability cuts.
`Linked.captured_header` relates the physical procedure signature to the
nominal scope selected by the loader. `Vacancy.captured` proves that the
worker excludes every source name marked `:vacant` from the corresponding
published exit, including when the file imports a type named `vacant`.

`Protocol.grants_iff` recognizes exactly the permutations of the
canonical inspected grant list with the needed library imports.
`roundtrip` and `exact_identity` connect the inspector to its reader.
`Linked.declarations_prepared` and `AuthoredWorker.authority` recover a
compiled physical worker with the ordered markers from its signature before
frame expansion and bare-type inference. `Protocol.authored` recovers the original header and its three lists of
protocol markers through arbitrary imported nominal scopes.
`Protocol.fromFiles` recovers the indexed original header of a textual
Core worker, its Unicode tokenization and three delimited clauses. The
grants of the worker passed to compiler configuration correspond exactly
to the written markers and explicit exit inheritance. `AuthoredWorker.libraries` gives the exact imports and their leading
position in declaration order. `AuthoredWorker.required` locates the
source import of any protocol used at a worker boundary.
`Physical.Bytes.direct_operands` proves the same field and extent
resolution for ordinary, isolated, restricted and tail calls. `direct_record`
preserves the exact operand index of a record field, `direct_clash` rejects
its collision with a layout name, and `call_line` recovers these operations
in the presence of source labels.

`Call.Supplied.members_iff` specifies each expanded frame member
and the separately retained source introducer and suffix.
`installed` and `inference` recover the structured cut and its
use in physical type inference. `ordinary_iff` gives the exact
invocation emitted for a frame cut without scalar writebacks.
`Call.Forwarding.policy_iff` relates a restricted call to its source
bindings, including each `input => result` at one position. `positions`
shows that the cut selects the same bindings after introducing the
private places for writebacks, and `policy` gives the original root of
each resulting permit. `Forwarding.line` proves that the accepted statement
emits the specified limit on a call at the same location. `Installed.bindings`
relates the selected policy to the input order in both the type constraints
and the actual emitted instruction. `Linked.fromFiles_policy` yields the
assigned PC in the worker supplied to configuration. Its `PolicySite`
records the same source address and each operand after frame expansion,
byte-layout resolution, and scalar staging. `PolicySite.read` and
`policy_eq` tie the selected limit to the metadata at that PC. `bound`
proves that the invocation read there binds the expected target and slots.
`Linked.fromFiles_physical` pairs each worker with its original declaration.
`FileWorker.tokens` recovers the Unicode sentence at its physical row,
`target` and `initial` preserve every direct-call argument across imports,
and `policy` follows an original restricted call through those substitutions.

`Policy.fromFiles` and `Policy.fromSource` give a `Review` for every
limit-bearing call in the checked program. It records the safety graph,
the application selected at the same PC, and any deferred generic fact.
`Review.concrete` discharges the requirement for a caller without type
parameters. `Discharged.resources` resolves each permit to a live input
and ordered, typed field projections. The call either has a safe isolation
verdict or every event in its inferred flow matches a permit with the
same effect and input, at the named field path or a descendant. The
claim concerns the checker’s inferred effects.

`Policy.Children.project_iff` specifies the ordered permits given
to a lowered exclusive-child worker. A selector for a declared
child stays scoped to that child. The shared owner and bounds
are distinct inputs excluded from the projected permits by
`Projection.hidden`. `Children.lowerLine` identifies the rewritten
invocation and its retained grants and continuation. `Sent.selected`
proves each projected permit selects the same actual operand and
declared formal across the shift. `Children.frames` gives that
formal correspondence for every lowered worker. `Children.provider`
proves no native leaf has an exclusive child in an accepted lowering.
`Children.layouts` supplies the child window count of its physical
worker. `Children.Implicit.invocation` covers any call prepared
inside a worker with such a window. An omitted cut can succeed
only with zero callee formals and zero actuals. `Implicit.checked`
shows that its final allocated call has no slot operands. Calls
between child declarations bind before expansion and supply the
owner and the selected bounds explicitly.

`Children.Wrappers.adapters` identifies the invocation in every
generated split and range wrapper, including its PC, callee and
coordinates followed by the authored ordinary formals. `editor`
gives the resident editor's callback, with the original slot names
in declaration order and both continuations. `read` retrieves the
complete selected arguments even when a slot is named `else` or
`with`.

`Policy.Binding.fromFiles` and `fromSource` start at successful
ordinary compilation of captured files and standalone physical
text, respectively. An authored procedure has its own published
worker when it is a single implementation (any concrete caller,
or a generic caller outside an open floating family).
`Published.physical` recovers a `Receipt` for each restricted
row from the original file through import renaming, group
expansion, scalar writebacks, declaration binding and actual
instruction allocation. `Receipt.authority` connects the original
lexical selectors to the checked safety review for a concrete
caller. Its entire limit is the ordered source list projected
through a single shift for zero, one or two children. Every
reviewed permission identifies its original effect, fields
and input. `Receipt.checked` gives an `OperandLayout` with the
same shift for the complete supplied argument list or its
implicitly selected prefix. `OperandLayout.selected` identifies
the lexical selector and original input for each issued argument
at a permitted position, including scalar forwarding.
`Binding.Link.original` also preserves the ordered grants and
continuation of an arbitrary direct invocation.

`Policy.Families.checked` covers the complete physical-worker
inventory of the same compiler result. For an open floating
family, `pair` gives the checked binary32 and binary64 workers,
their exact substituted headers and each specialized source row.
`Pair.physical` obtains both issued receipts for one restricted
input row. `Implemented.physical` gives the receipts for either
form of procedure. `Families.Receipt.checked` discharges the projected
lexical policy at each width, including calls to other families.
`Diagnostics.Filesystem.Input.policies` connects the result to
the captured bytes of each physical file in a successful
`Vive.Compiler.load`.

`Policy.Transport.checked` recovers the actual body-checking input
after declaration binding. Every ordinary worker there has a
`Published` worker with the same name, origin and type parameters.
`Published.route` follows each direct invocation through dispatch,
variant matching, argument preparation, field placement, loan
release and SSA allocation. It identifies the requested and selected
target, the bound input list, the selected types and the argument
indices in the final instruction. `Route.same` preserves every
annotation on the source row. `Published.restriction` recovers the
solver’s review of the policy at its final PC. `Restriction.resources`
discharges that policy when the caller has no type parameters.
These results follow from successful closed admission.

`Policy.Origin.fromFiles_iff` and `fromSource_iff` describe a
proof-side reader that retains the frontend declarations during
compilation. It checks the ordered restricted calls in each caller
against the checked instructions, including the location, target,
permits and every selected argument. Their PCs may differ.
`Origin.files` and `CoveredWorker.physical` give a `Witness` for
each restricted row in an original physical procedure when the
reader succeeds. `Witness.selected` identifies the argument slot in
the checked call corresponding to each lexical permit after staging.
`Witness.resources` gives the concrete safety review for that same
policy when the caller has no type parameters.

`Call.Permissions.limit_iff` gives the exact effect, operand and field
selection of every restricted call. `reparse` preserves the policy under
any new operand names after canonical numeric rendering. `Ebnf.PermitRule.syntax_iff`
and `Restricted.terminals_iff` identify the packed words of the maintained
permit grammar, and `Reference.readLimit` resolves their operand paths.

`Protocol.cut_iff` and `call_cut` describe explicit endpoint transfers
and protocol sides, including the implicit left side. `capabilities_iff`
characterizes all three boundaries of a physical signature. In a
lexical header `Authority.success` and `refusal` recover exactly the
input grants on inherited exits without extra markers. `Linked.Worker.authority`
carries these judgments for the prepared source of each typed worker.

`Layouts.Index.signatures_grounded` finds the declared slot or first
non-vacant typed exit for every signature seed used by physical type
inference. `Index.selected_iff` identifies the precise declaration
chosen at each call, giving same-file names priority over exports.
`Index.host_iff` and `Index.member_origin` identify hosts and qualified
fields by their declaration tokens. `Layouts.Rules.Deduces` defines
inference directly over source signatures and instructions, including
host/owner operations, slice reads, moves, positional/explicit calls
and fork partitions. `Rules.parameter` identifies a finite source
derivation for every changed formal at its exact position. Under
consistent source constraints `Rules.inferred_iff` and `resolved_iff`
characterize all solutions to a bare parameter without typed exits.
The latter applies when the file set needs no frame expansion.
`Rules.hole_stays_bare` leaves ungrounded components, including recursive
call cycles, unannotated at the end of the layout pass. In the subsequent
header reader, `Resolved.spelling` uses `word` for a formal with no
annotation or typed exit.
`Layouts.Inference.close_spec` gives finite derivations for the physical
type solver, preservation of initial facts and saturation of reachable
keys. For a coherent constraint graph, `close_iff` and
`order_independent` establish exact lookup and queue-order independence.
`Inference.publishes` connects the graph to every changed physical
parameter, preserving its role and existing annotations. The graph
supplied by `Layouts.constraints` is the starting point of this theorem.

`Layouts.resolve` preserves module and declaration order, lexical
identities, labels, and the exact source coordinates of every body
row through layout expansion and inferred parameter types.
`Linked.declarations_physical` obtains a typed worker for each ordinary
declaration in the initial module set. `Worker.pc_iff`, `unique` and
`site` recover its unique original row and location from each emitted
PC. `Linked.declarations_fault` recovers an explicit source fault
for every such instruction in the resulting program. Given standalone
physical Core text, `Linked.standalone_fault` recovers its one-based
position, lexical token sentence, optional label and literal command.

`Linked.parseLinked_iff` describes the linked declaration stage after
layout resolution. `Linked.inventory` preserves the order of the raw
procedure roots selected from each source module. `Plan.members` and
`Plan.each` trace each published worker to its declaration and include
every selected instance. `Plan.physical` yields a typed worker for
every ordinary procedure. `Typed.lexical`, `signature` and `labels`
recover its file, location, lexical name and slot names, the resolved
type parameters, arguments and exits, and the authored labels and
their in-bounds positions. `Typed.pc_iff` assigns every emitted PC to a
unique input row and its exact interval in the expanding body. `AtPC.origin`
recovers the authored file and line. `Typed.fault` recovers the explicit
fault command after its optional label. `Linked.parseLinked_fault`
recovers the containing module, declaration, typed worker and original
row for any linked fault, including when the program also contains
maps, tables, methods and providers.

For C-LEX-001, `CoreSyntax.physicalLine` gives the unique line boundary
and source intervals whose spellings the module reader sees. Its
`Tokens` derivation determines where a word ends, including quotes,
escapes and nested angle brackets. `Unicode.physicalLine_iff` gives the corresponding
character grammar and token spellings. `Header.parse_line_iff` relates these tokens
to the ordinary procedure header. `Resolved.declared_source` covers ordinary
and trusted provider frames through resolution of argument roles and both
typed exits. `Types.typeApplication_iff` gives the character grammar
of nested arguments. `Types.read_iff` characterizes arrays, numeric
ranges and generic applications without a fuel premise. `Types.resolve_iff`
interprets the resulting tree in its constructor scope.
`Resolved.Contract.parameters` describes declaration bounds and
`Resolved.Contract.typedAt` derives each argument type in that scope. `Header.foreignBinding_iff` describes the provider modifiers.
`Body.read_positions` maps authored labels to instruction positions after
physical statement expansion. `Body.finished` gives the source label order,
uniqueness, bounds and preservation of the resolved header. `Call.call_iff`
specifies the operands, grants and edge of a textual call, and
`Call.words_normalize` proves that rendering it preserves its meaning.
`Call.recheck_call` recovers the target, continuation and ordered operands
from the invocation used during specialization. `Decode.resolveLine_iff`
characterizes every resolved control edge given the operation decoder
and label table. `Decode.resolve_bounded` establishes that all its
destinations lie inside the body from the bounds on that table.
`Decode.code_iff` lifts the relation to every PC in an admitted resolver
graph and accounts for the projected-field read-only check. For an
ordinary refusal suffix, `Refusal.raw_request` and `Refusal.call_request`
identify both graph destinations in that body. For finite view terms,
`View.complete_iff` characterizes the recursive tree of accesses and
child loans. `view_instruction_iff` links it to the checked opcode.
`Ebnf.link` reads both EBNF blocks in the Core reference and witnesses
selected productions. `Ebnf.search_views` equates the grammar recognizer
with the complete production view parser. `Ebnf.resolved_view_included`
and `Ebnf.control_included` give derivations of the shown instruction
forms with ordinary names. `Ebnf.edges_iff`, `Ebnf.storage_edges_iff`,
`Ebnf.provider_mode_iff` and `Ebnf.table_width_iff` relate the reference
alternatives to their concrete representations. `Ebnf.source_type` and
`Ebnf.typed_slot` derive every accepted spelling with whitespace
removed, including dotted slice constructors at any depth.
`Ebnf.rendered_type` covers all canonicalized types. `Ebnf.signed_bound_iff` and
`Ebnf.integer_type_iff` give exact equivalence for numeric terminals.

`Physical.Nominal.header_iff` covers record, resource, variant, host
and opaque declarations, including their admissible visibility and
mobility markers, generic names and the opaque field restriction.
`members_iff` specifies the ordered layout attributes, optional root
or paired origin, fields and derivation suffix. `Members.words`
recovers the original words. `collection` gives source order and
unique names for the complete linked inventory, and
`Collection.member_iff` recovers the original module and declaration
associated with a typed record.
`declaration_iff` characterizes the complete typed declaration with
ordered lexical fields, variant cases or interface members. Product
fields are initialized and distinct. `Fields.origin` recovers the
name and type of each field from its source token, and
`Read.visible` gives the ordered readable subset. `Read.alignment`
recovers a decimal power of two from the originating clause.
`Read.variant` gives the nonempty, distinct tag sequence and its
payloads. `linked_host` identifies the presence of a borrowed host
record directly from the original headers.
`Ebnf.Nominal.Rules.conforms` links the physical declarations to the
maintained `storage-nominal` production for every successfully linked
and checked module set. `Conforms.header` derives every original
nominal header. `Conforms.original` recovers the typed source and
the EBNF derivation for every checked nominal. Each terminal group
spells a physical word, with compacted internal type whitespace.
`Ebnf.Reference.readNominals` returns the checked inventory with
these proofs.

`Physical.word_iff` specifies unsigned word literals using decimal or
hexadecimal accumulation. `Physical.outcome_iff` also describes the
malformed-hex and overflow diagnostics and the register operand case.
`Physical.Bytes.source_iff` starts from the actual declaration text.
`ByteDeclaration.by_byte` and `.by_name` give unique fields and
`Fits.within` bounds every occupied byte. `Ebnf.ByteRules.notation_iff`
characterizes the byte declaration’s grammar terminals, and
`Ebnf.Reference.readByteFields` recovers them from an accepted layout.
The five terminals of each field concatenate to its original word.
`Physical.Bytes.collection` connects the published byte-layout list to
all matching original headers in module and declaration order. The
layouts have distinct names. `member_iff` recovers a declaration in
either direction across inference and layout expansion.
`Physical.Bytes.resolve_iff` gives the exact substitution of named fields
and extent operands. `read_field`, `write_field` and `set_extent` use
the layouts recovered from original declarations. A field access
expands to its offset and layout while retaining the source label
and continuation. `ambiguous` identifies an extent/record name conflict.


`Physical.Provider.effect_iff` specifies the typed provider effect,
including protocol roles, nowait, the identity and optional wait flag.
`Contract.operand` and `.flag` identify the actual slots at the
stored ordinals. `.creation` proves a new identity occupies a fresh
word returned on success alone. `typed_iff` links the full foreign
header, callback types and resolved effects to the emitted worker.
`linked` locates that worker for each header in the original module
set through layout inference.
`Ebnf.Provider.Rules.declaration_iff` links the physical header
reader with lexical name checks and the maintained `storage-foreign`
production. A C or vtable target can carry callback, effect and ABI
annotations. A region names two owner fields under `nounwind noescape`.
`Ebnf.Framed` joins these terminal groups to the ordered signature
clauses. `Rules.typed` obtains the name, callback and effect syntax
from the typed provider under the native target’s name condition.
`Ebnf.Reference.readProvider` certifies a raw physical header.

`Composition.link` links both maintained grammars. `Reference.read`
tries the original Surface profile and then the composition of logical
Surface declarations with physical Core intervals. An interval starts
at a column-zero header. It can contain an immediate provider, method,
binding, bytefield or nominal header, a named frame, a literal table, an assembly block
with Surface fragment calls, a Surface fragment with assembly members
or a single-line static header with an indented physical frame.

`Composition.window` locates each interval in the original rows and
`reconstruct` recovers the complete text. `closed` and `embed` show
that adding a physical alternative to `logical-declaration` preserves
grammar closure and every Surface derivation. `document_iff` relates
a complete sequence of certified intervals to one derivation of
`program` in that extended grammar. Interval-local Surface tokens
retain their original lexical text, layout and angle witnesses.
`Reference.read_iff` decides the source language at these boundaries.

`Composition.Reference.prepare_iff` checks the input produced by the
compiler’s family and fragment passes. `Prepared.actual` identifies
its exact expansion in a successful `Source.prepareFrame` result
using the same imports. At this stage `Assembly.original` derives
the concrete `storage-assembly` production including the closing
row. The maintained replay checks both stages on the SHA-256 source.

`Physical.Maps.set_iff` gives each layout set’s nonempty ordered
members and distinct tags. `grid_iff` and `grid_length` characterize
the Cartesian product, taking one tag per bound parameter. The
expanded name replaces each matching marker in assignment order.
`render_iff` gives its exact UTF-8 substitution and
`Renders.spelling` preserves the balanced template name class.

`Physical.Maps.expand_iff` characterizes the complete map header,
resolved source and destination, visibility, reversal and context.
`linked` obtains the actual set inventory and every generated
worker from successful frontend declaration admission.
`Published.count` gives the product size and locates each of its
instances. `formals` describes the worker’s slots and both exits.
`mapper_iff` and `checked` give its contract at Core declaration
checking, including the separate destination required for reversal.

`Ebnf.Maps.Rules.entry_iff` and `operand_iff` characterize packed
layout tags and operands in the reference grammar. `layouts_iff`
covers a whole layout set. `expand_iff` derives each original
symbolic header from production expansion under declared sets.
`program` supplies these proofs for every layout set and map
in a successful frontend input. `Reference.readMap` certifies
syntax before name resolution and `readMaps` links the graph.

`Ebnf.Tables.Rules.table_iff` identifies the literal table header,
optional offsets clause, rows and closing marker in the linked
grammar. `Rules.typed` and `Rules.offsets` derive the grammar from
the primary and companion workers. `Reference.readTable` checks the
header and every nontrivial row. `Composition.TableBlock.original`
preserves their boundaries in a source interval.

`Physical.Tables.procedure_iff` characterizes the literal table
reader by the ordered contribution of every word on every source
row. A numeric word fits its width, a quoted `u8` string supplies its
decoded bytes, and a `be` literal fills one word in big-endian order.
`big_value` gives its natural-number value. `Rows.origin` traces each
stored word to a source token, and `Contents.check` proves the table
passes the Core width and count checks. `linked` locates its lookup
worker with those exact words after layout resolution for headers
with no procedure signature. `Declared.lookup` identifies its two
exits and its three instructions.

`Physical.Tables.Offsets.finished` gives the exact two declarations
published at the closing row of an `offsets` table. `rendered`
identifies the initial zero and cumulative decoded lengths, and
`positions` identifies the corresponding source rows. `contents_iff`
proves that the index table fits precisely when its row count including
the initial endpoint fits the table limit and its endpoint type can
represent the total payload length. `published` gives both workers
when the frontend admits the retained declarations. `qualifier` and
`policy` identify the refused `policy table` headers.

`Physical.Assembly.declaration_iff` gives the raw assembly leaf, signature
and ordered target sections. `requirement_iff` describes architecture
macros, CPU feature queries and bounded CPUID coordinates. `Section.first`,
`.inputModes`, `.clobbers` and `.instructions` identify each alternative’s source rows.
`memory_inputs_iff` characterizes the admissible register-or-memory names as live word parameters.
`File.Trace.instructions` gives the ordered pipe members of an indented
instruction block. Clobber ranges retain their spelling through admission.
`Header.assembly_iff` describes the signature indexed at the block header.
`inventory` locates the corresponding worker in the frontend, where
`Indexed.signature` recovers its expanded frame.

`Ebnf.Reference.assembly_iff` proves that the physical reader succeeds
exactly when the header and all target sections admit their Core grammar
productions at the original row and clause boundaries.
`Ebnf.Assembly.Source.original` derives `storage-assembly` for the same
words, including each raw instruction and the final `end`.

`Physical.Assembly.template_iff` characterizes named input and output
references with an optional register modifier and a closing bracket.
`checked` traces operand names and live slots from Core admission to
the checked worker. `checked_output` locates a complete reference for
each fresh result on every target and gives its exit occupancy.

`Physical.Bindings.binding_iff` specifies the method reference, target
parameters, concrete arguments and open receiver positions. `collected`
and `member_iff` relate the published binding list pointwise to its
original module paths and headers. `Linked.RowKind.inventory` gives the
source order of aliases, layout families, bytefields and bindings.
`Ebnf.MethodRules.method_iff` and `.signature_iff` characterize
acceptance by the physical method and signature readers through
the linked storage EBNF. Each clause occupies one terminal group.
`ProcedureLine.flatten` recovers the complete source words and newline.
The grouping splits on the first standalone `ok` and subsequent `err`,
and the method name must denote a declaration. `MethodRules.binding_iff`
adds the EBNF derivation to the resolved binding. `Reference.readMethod`
and `.readBinding` produce these certificates from the parsed headers.
-/
