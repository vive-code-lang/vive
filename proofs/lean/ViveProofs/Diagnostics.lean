-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Physical
import ViveProofs.Diagnostics.Specialization.Positions
import ViveProofs.Diagnostics.Editor.Navigation.GoTo
import ViveProofs.Diagnostics.Editor.Navigation.Receiver
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Procedure
import ViveProofs.Diagnostics.Editor.Projects.Globals.Typed
import ViveProofs.Diagnostics.Editor.Projects.GoTo
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Client
import ViveProofs.Diagnostics.Editor.Projects.Message
import ViveProofs.Diagnostics.Editor.Projects.Lexical
import ViveProofs.Diagnostics.Editor.Projects.Client
import ViveProofs.Packages.Loader.Checked
import ViveProofs.Packages.Loader.Files
import ViveProofs.Diagnostics.Editor.Navigation.Supply
import ViveProofs.Inference.Origins.Published
import ViveProofs.Packages.Loader.Product
import ViveProofs.Diagnostics.Editor.State.Changes
import ViveProofs.Diagnostics.Editor.Reply
import ViveProofs.Diagnostics.Editor.Lexical.View
import ViveProofs.Diagnostics.Admission
import ViveProofs.Diagnostics.Bindings
import ViveProofs.Diagnostics.FlowIssues.Position
import ViveProofs.Diagnostics.Expansion
import ViveProofs.Diagnostics.Substitution
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Origin
import ViveProofs.Diagnostics.Linking.Reports
import ViveProofs.Diagnostics.SliceIssues.Origin
import ViveProofs.Diagnostics.Signatures.Checked
import ViveProofs.Diagnostics.Policies
import ViveProofs.Diagnostics.SourceRows.Rejection
import ViveProofs.Diagnostics.Debug.Source
import ViveProofs.Diagnostics.Filesystem.Export

/-!
# VC-018. Where did a diagnostic originate?

`fromFiles_error_iff` attributes a rejected snapshot to its first
failing stage, with the exact text the compiler issued. For concurrent
module reads or batches of framed bodies, `modules_error_iff` and
`orderedMap_error_iff` identify the first failure in input order.

`Expansion.fromFiles` transports a parser rejection from the first
failing expanded module to its template file, row and column.
`Address.read_render` proves exact recovery of the coordinates and
reason from all three parser formats given the file being read.
`Substitution.situated` identifies the original span behind any
character produced by the template scanner. `Substitution.binding`
recovers the exact parameter or interpolation that supplied its value.

`Editor.direct` and `Editor.imported` recover the reported URI, diagnostic
and token range from an addressed compiler error for a known, open
document. `Editor.selected_iff` characterizes the longest known path
with a parseable address suffix. This rule resolves filenames that
contain colons, spaces and numbers. `Editor.publication` recovers the
URI, diagnostics and current open version from the outgoing payload.
`Editor.Buffers.texts` identifies the exact text of each open buffer
in the validation snapshot. `Editor.State.notified` derives the
precise file, client URI, version and edited text after a successful
notification, including the files published again when an import
changes. `State.Session.selected` identifies the same parsed document
in the current overlay at every subsequent request. `Session.displayed`
traces the highlighted range to this document.

`Editor.State.serve_iff` characterizes a successful return of the
stdio server by its complete transcript of consecutive reads and
dispatches. `Transcript.resumes` describes resumption after any
finite prefix. `State.served` establishes the open-document invariant
at each exchange and determines the exit status from the shutdown
request. `Observed.edit` distinguishes the validated replacement,
its rejection, and a transport failure while sending the checked
result. `Observed.stale` derives the exact error returned for a
stale version. Protocol IO denotes the actual Lean stream operations.

`Editor.Broadcast.emitted_update` derives the actual state and
publication from a processed client notification in that transcript.
`Delivery.version` identifies the outgoing diagnostics for a changed
buffer, including its version for a unique client URI. `Delivery.each`
traces every posted problem to the validation that rejected its owner
against the live overlay, the exact error string and the addressed
document. An open target supplies its parsed text. An unopened target
uses a regular-file read with the editor’s empty fallback on unreadable
or invalid UTF-8 input. `Round.inventory` accounts for deduplication
using the editor’s JSON comparison. `Delivery.cleared` derives the
empty notification after closure removes the last owner’s problem.

`Editor.Position.fileMap` gives the scalar, byte and UTF-16 offsets
of every line start and of EOF. `Text.Coordinates.boundary` proves
that the shared index recovers all three offsets at a scalar boundary.
`Position.coordinate` computes a zero-based line and UTF-16 column
from the exact source prefix. `Position.parsed` locates each token
in its original row, including intact lines recovered after a lexical
error. `Position.displayed` identifies the range encoded in the
published diagnostic for a known path and positive line.
`Position.inside` proves that a column inside an indexed token
highlights its full spelling. A supplementary scalar occupies
two UTF-16 units.

`Editor.Position.inverted` maps the LSP position of every scalar
prefix back to its exact byte boundary. `Position.positioned` and
`Position.sited` recover the LSP position and the lexer site from that
byte boundary. `Position.slices` also
specifies offsets between surrogate units and beyond the end of the
file. `Text.LineEndings.exact_` proves Lean’s CRLF normalization.
`Position.changes_exact` interprets an entire batch of full and
ranged changes on scalars in client order. `State.changed` derives
the text, version and outgoing notification from an actual didChange.
`State.inspected` and `State.splice` identify the exact source slice
validated by a versioned body replacement.

`Editor.Navigation.response_iff` specifies the definition response at
each live cursor. `Navigation.definition` follows that response to
the protocol stream, and `requested_index` recovers validation of
the live index under its own URI and version. `selected_iff` identifies
the complete source token under the cursor. An indexed use takes
priority. `Navigation.before_exact` gives the complete qualifier before
the cursor and its starting position. Named lookup
considers the last visible local and then globals, and follows the
declared record fields of a place. `checked_definition` traces each
typed use to the binding token and type in its actual checked worker.
`Navigation.Supplies` identifies the direct module, the mixed value
frontend, or the admitted project image and source member that supplied
that worker. `Navigation.named` locates the full, single-line spelling
of a selected frame name.

`Inference.Origins.frontend_origin` traces every binding recorded
in an admitted Surface worker to its actual input formals or its own
statement syntax. `Origins.Expression` and `Origins.Block` resolve
each reference to the nearest same-named declaration in that lexical
scope. They include outcome patterns, loops, task launches, nested
blocks and declarations preceding a use. `Origins.generated` derives
the scope judgment from the production solver. `Generated.edges`
carries it through specialization, effect publication and finishing.
`Origins.frontend_worker` identifies the declaration providing the
initial parameter tokens. Registration selects the last matching
authored header. A freshly generated instance uses its own header.
For any restored graph, `restored_origin` derives the complete lexical
path starting from the checked declaration's own parameter tokens.
`Origins.restored_at` traces each indexed site to a declaration in
the original graph. Its binding path holds before template substitution,
projection expansion, import renaming and forwarder synthesis.
`Navigation.source_definition` connects that original syntax tree,
parsed from the exact client buffer, to the location returned in an
actual definition reply using the scalar file reader.
`Navigation.buffer_definition` gives this guarantee for every checked
variable selected in a standalone protocol transcript, including
mixed graphs and finite prefixes of a live session. The initial state
can include a Core provider. `Origins.Mixed.original` proves the
module's extended names are distinct after physical frame projection,
and traces the binding back to the original declaration. The reader
retains each physical companion from its own parse.
`Navigation.go_to_definition` takes the actual cursor and typed index
lookup in a standalone client transcript. It identifies both the
selected token and its binder as maximal, same-spelled identifiers
from the identical input lexer stream. The reply writes the document
URI and the full binder range measured in UTF-16 units. Source
membership follows from `Origins.Tokens.document_pair` over the
complete original syntax. `Position.Scanned.identifier` relates the
editor’s token selection to the parser’s occurrence at that position,
including rows recovered after a lexical failure.
`Bound.separate` excludes synthetic parameters attached to the
callable’s own site. Forwarding parameters use generated ordinals.
`Origins.forward` and `Origins.frame_signature` characterize the sites
introduced by those transformations.

`Editor.Projects.lexical_path` separates an authored manifest spelling
from an identical package-qualified Core label. `addressed` follows the
selected address through canonical path lookup, and `presented` joins
that result to the original code, range and open document version.
The path recognition uses the longest valid label in the known files.

`Editor.Projects.Refresh.delivered` traces a configured language server's
published diagnostic to the validation of its owning document. For an
owner assigned to the project, a provider-first manifest identifies
the issuing package check against the current overlay.
`origin_iff` and `Lineage.split` place that check in the actual
manifest traversal, between its exact IO prefix and suffix. Every
consumer propagating the message did so through its first failed
dependency. `Complaint.address` follows a recognized label to its
canonical path. `Published.visible` identifies the open target URI,
version, source text, reported code and UTF-16 region for the longest
recognized absolute label. Manifest ordering, OS path resolution and
stream writes cross the external adapter boundary.

`Navigation.Headers.procedure` starts with the actual frame lexer and
a successful braced procedure read at any cursor. It derives the
displayed site of the full declared name. `ordered_rows` and `aligned`
recover the exact suffix after that keyword in the row index, including
headers sharing a line. `opening` recovers the declaration's lexical
parts across generic names and placement hints. No registration or
binding premise is needed for this header result.

`Navigation.Headers.span_iff` and `after_iff` characterize the
consecutive frame-word parts immediately following a procedure keyword.
`matched` uses the parser's own normalized spelling across whitespace,
comments, backticks and line changes. `Printed.different` distinguishes
the first name token from the declaration keyword even for `proc proc`.
`Written.range` gives the full UTF-16 range from the original first
and last tokens. `field` also covers the direct name search on a physical
header row. The compiler's diagnostic site is the keyword.

`Editor.Projects.Globals.from_source` covers a global reference after
checked local uses and frame bindings have been considered.
`Entry.worker` recovers the actual private linker identity from its
owning file and original name. `Entry.spelled` recovers the selected
source spelling and full UTF-16 range. `precedence` and `located`
give the file's private declarations priority over competing globals,
including when the file is addressed through a manifest symlink. A
retained private Surface declaration supplies its original name token.
`Owner.origin` recovers its grammar declaration and live source text
or the published worker and its catalog registration. `installed`
identifies the original read, including its overlay lookup and file
capture, for each symbol. The definition response carries the selected
location for the issued package index in the observed client transcript.

`Globals.typed_definition` derives the name's original grammar item,
token spellings and complete UTF-16 range in the live buffer and the
actual JSON-RPC response. This applies to a selected file-private
declaration after checked uses and local bindings.
`Grammar.Lexer.lexMixed_of_lex` proves that every successful strict scan
gives exactly the same token spellings and positions in the mixed lexer.

`Editor.Projects.project_definition` identifies the source of a typed
local definition across a configured project’s actual request history.
Its `Source` recovers the listed manifest, checked package, worker,
parsed logical unit and exact live text. `Headers.admitted_unique` derives
distinct registered headers. `Source.binding` and `Source.exact_` give the
original lexical binding and its two exact identifier tokens, including
shared implementations. `Projects.go_to_definition` covers every
configured or standalone reader in a live client transcript, including
the exact binder URI and UTF-16 range sent to the requesting editor.
`Admissible.refresh` maintains
the provenance of installed and retained images. `Built.files_read`
accounts for each canonical path, overlay or disk read, and reuse of
a previously parsed document with that path and text.

`Packages.Loader.admitted_product` recovers the compiler admission
of a source package from its actual filesystem loader. `Loader.loaded`
traces the editor index through that loader to logical preparation.
`Input.checked` recovers the checked pipeline and exact input inventory,
`Checked.worker` identifies each registered worker, and
`Input.source_file` gives the canonical path, overlay precedence and
parser result for every retained implementation.

`Editor.Capture.loadRoots` follows the production filesystem reader
through canonical path resolution, implementation selection, recursive
imports and lexical binding. A successful result includes each root
under its selected path, with distinct physical names. For every
captured physical file present in the overlay, its stored text is
the supplied text. `Capture.physical` recovers a successful public
`Compiler.fromFiles` check on that actual snapshot from a successful
physical editor validation. `Accepted.buffer` identifies the open
text in the snapshot. `Capture.validate` distinguishes a package
index, a checked Surface program and physical Core admission.
`Capture.proposal` applies this result to the draft used to validate
an edit. Its target uses the replacement and other open physical
inputs use their current buffers when captured. Path selection uses
the actual results of filesystem canonicalization.

`Editor.Lexical.loaded` covers the Surface filesystem traversal.
It reconstructs a finite sequence of actual reader steps and the
resolve, read and parse actions behind every unit. Physical paths and
module names are unique, and each recorded logical label has a unit.
`Loaded.first` identifies the explicit entry text. `Loaded.preferred`
and `.buffer` describe supplied imports, whose lookup checks the
virtual label, full logical path and canonical path in that order.
An imported open buffer supplies the parser text, with no disk copy
in the freshness table. `Lexical.document` and `.edit` connect these
results to the graph used in successful lexical editor validation.

`Editor.bodyEdit_iff` characterizes a successful versioned proposal.
The compiler parses the replacement fragment, refreshes the project
and validates the revised document against the draft overlay. Both
validations consult the same proposed text. `Editor.bodyEdit` recovers
the unique replacement and its document URI, version, body range and
new text from the reply fields. `Editor.stale_edit` rejects a stale or
absent requested version before a draft reaches validation. These
results describe the returned JSON and the sequence of IO actions.
The filesystem and transport execute those actions externally.

`SliceIssues.fromFiles` follows the public compiler's rejection through
input expansion, parallel-provider forwarding, and exclusive-slice
lowering. Given successful scope installation, `SliceIssues.selected`
locates a failed adapter request at a signature, body row or method
binding of the frontend input and carries its exact diagnostic to the
caller. Pair discovery precedes resident discovery and method bindings.
`Issue.unique` identifies the rejected procedure, instruction and both
successful prefix states. `Pair.causeOf`, `Edit.causeOf` and
`Bound.causeOf` expose the malformed target, failed name lookup or
incompatible resident signature. `RowProblem.causeOf` identifies a
failure during subsequent rewriting at the first invalid instruction.
`ExclusiveSlices.editTargets_produced` locates the source request
responsible for each generated resident adapter on success.

`Bindings.fromFiles_instruction` connects the exact issued PC and
reason to the final file-loader error. `Bindings.prepare_error_iff`
identifies the first failing declaration in the linked body order,
including cached packages. `Cache.unmasked` proves that reuse cannot
hide a resolution failure. `Bodies.resolve_error_iff` locates the rejection
within dispatch, pattern matching, operand preparation or instruction
resolution. `Preparation.At` and `Resolution.At` identify the exact
instruction, the builder from its successfully checked prefix, and
the cause rendered at its source location. `SourceRows.rejected` proves
that every resolver rejection begins at a position of its input signature.
`SourceRows.fromFiles` carries the first such rejection through the
file loader, with preceding declarations successfully inspected.

`FlowIssues.fromFiles` identifies the first rejected local declaration
once binding succeeds and body preparation fails. A resolver rejection
has its original signature location. For an invalid initial loan,
`Invalid.missing` identifies the first missing root in the first
rejected live slot. An instruction failure identifies the complete
history of successful visits, the last worklist frontier, its exact
cause, the originating header or body row in the selected signature
and the rendered message. `First.unique` proves that history, site,
cause and message are unique. `flow_iff` and `states_iff` characterize
the errors for both production flow reports on in-range graphs.
`FlowIssues.fromFiles_site` traces the exact diagnostic prefix
through linked binding to the frontend input. `Signatures.inventory`
assigns each bound declaration to a retained source or a generated
adapter with a single originating location. Shared exchange and swap
intrinsics have their respective synthetic locations. An invalid loan
can also identify an explicit slot location. `Signatures.checked_site`
applies the same provenance to every instruction of a checked graph.

`Dispatch.reported` identifies the first rejected dispatch by its
source PC. The reported error contains the source location and the
failure from resolving the arms and continuations. On success,
`Dispatch.original_location` and `Dispatch.generated_location`
recover the site of each emitted instruction.

`Filesystem.host` starts with the results of `Vive.Compiler.load`
and `runHostObserved`. For a fault in a submitted module, its
source text encodes exactly the bytes returned by the regular-file
read at the captured path. If this file is standalone physical Core,
the theorem recovers its literal fault, declared name, line and
full diagnostic even when its imports use other source forms.
`Filesystem.exported`, `grouped` and `marker` give the corresponding
source bytes and literal position for a retained fault in a stepping
C export. Both results identify a separate library origin when the
selected graph has a reachable structural-key operand. They use
the byte arrays returned by the filesystem and the logical UTF-8
decoder. `Filesystem.Input.grants` derives foreign grant visibility
when the loaded inputs are all standalone Core.

`Specialization.fromFiles` starts with successful `Compiler.fromFiles`
and `runHostObserved` results and a fault in the report. It recovers
the issuing activation and its exact declaration and fault PC in the
frontend program for the submitted files or the embedded structural-key
library. `Specialization.Located.message` derives the full runtime
diagnostic from that original row and the authored procedure name.
The issuing frame also identifies the specialized worker symbol.
`Authored.identity` links the printed procedure to the declaration
before layout resolution. `Authored.identifier` gives its exact
original physical identifier, including after nominal substitution
and import renaming. `Captured.Spelling.packed` derives the head of
the written declaration for packed generic parameter lists.
`Specialization.words` gives the exact error seen by `runWords`.
`Specialization.reachable` identifies the original reachable fault
and its new label position for each reified fault in a generic clone.

`Specialization.authored` uses the same premises to recover the input
snapshot, ordinal, path, text and original module declaration before
layout resolution and typing. Its selected command after an optional
label is exactly `fault`. The snapshot comes from the submitted files
or the structural-key library. `Captured.instruction` proves that
lexical target renaming preserves labels, opcodes and fault words.
For a direct standalone Core file, `Authored.literal` identifies
the numbered Unicode source line strictly between its declaration
header and closing `end`, with the exact text of the host diagnostic
at that path and line. This physical-line theorem permits lexical
renaming and assumes the selected file uses its text parser with
empty frame inputs. `Specialization.physical` gives the analogous
result for an entire snapshot of standalone Core files, with a
separate case for a fault issued by the bundled library.
`Specialization.physical_origin` supplies the reachable key-bearing
instruction required by that case. `physical_submitted` excludes it
when the selected instances have no reachable key operand.
`single_file` takes this condition directly from the supplied
graph's `noKeys` test and recovers the literal line in that file.
`Captured.restored` derives the physical row correspondence for
multi-file snapshots of standalone Core restored against their
supplied import edges, including populated nominal scopes.
`Specialization.restored` locates a fault at its original file
ordinal and literal row in those snapshots without any selected
reachable key operand. `Specialization.textual` includes the key
library case and allows imported nominal types.

`Specialization.lowered` and `reachableNamed` trace every PC of
the two production root selectors. `Recorded.pc` yields its actual
row and the corresponding submitted position, slice intrinsic,
loaded library template or directly synthesized key location.
`direct_location` gives the generated symbol and row number. Both
key cases retain the request and concrete image used by rechecking.

`hostSite` starts directly with a fault in a successful `runHostObserved`
report. It identifies the actual specialized graph, initialized arguments,
issuing frame and PC, reached by serial execution or a selected scheduler
tick. The concrete image was rechecked, and the message uses the location
of its exact `fault` row from the resolver. `wordSite` carries this
message through the scalar runner. Both theorems work for any supplied
program and require only the observed public report and fault.

`Diagnostics.certify files root` loads the captured declarations and checks
the graph used by the Reference host, including its private symbols.
`Report.hostOrigin` starts with a fault in the public report and identifies
the frame that issued its exact text, its original definition and the
authored `fault` or `fault()`. In a scheduled run it gives the issuing
tick, task path, active frame and suspended callers. In a serial run
`Report.hostFault` also recovers a corresponding execution before jump
removal. The certificate inspects the captured source text and checks
each fault reached by control-flow alignment. For scheduled graphs it
also checks that this alignment covers every fault instruction.

`Sites.fromFiles` and `Sites.rechecked` recover the selected signature,
preparation stages, resolved code and SSA read map of any allocated PC. `Sites.Fields.placed`
gives the exact stream of operation/row pairs after field placement,
with branch destinations abstracted. Each input has a unique span
containing its original instruction between the required transfers.
`Sites.Loans.elaborated` preserves that stream and appends the exact
release chains from each outgoing edge. `Sites.finished` identifies
the resolver PC of any final return or fault, with the original row
and its distinct `return ok`, `return err` or `fault` tokens.

`SourceRows.allocated` traces any allocated row to the header or a
body position of the selected signature before dispatch expansion,
matching calls, operand elaboration and refusal suffixes.
`SourceRows.fault` proves an allocated fault has its identical row
there, including metadata. `SourceRows.signature` identifies this
position for the issuing activation of `hostSite`.

`Signatures.checked` and `Signatures.rechecked` trace each explicit
fault all the way to a declaration and PC in the checker's **input
program**. `Signatures.FaultAt` retrieves its lexical name, origin,
header and complete row, allowing specialization of type arguments in
the row's call metadata. The proof follows value slots, staged results,
joined providers, exclusive slice workers, generated adapters, private
renaming and float widths. `Signatures.concrete` applies directly to a
`hostSite` witness and identifies the fault in its concrete image.

`Clone.named` recovers every named generic instance and its original
checked procedure at the same index in the image sent for rechecking.
The lexical name, file and declaration site survive cloning. `Clone.Output.site`
identifies the source PC, original operation and exact generated segment
behind a row carrying a source location. `Clone.Output.slice` gives the
reverse direction. Each reachable instruction reifies to one to three
rows starting at its assigned label, including a key snapshot when
needed. `Clone.Output.fault` identifies the single row for each reachable
fault. Native leaves and byte maps retain their existing body rows.

`KeySources.generated` identifies the actual structural-key library
snapshot. Its requested workers are generated in input order, followed
by helpers from the parsed library. `KeySources.source` distinguishes
direct traversals with a fixed primitive vocabulary and concrete
calls, and library workers whose exact source body is retargeted.
`KeySources.fault` recovers the identical fault row from the library
at the same PC for any fault in the generated closure.

`Debug.atPC` recovers the local file and line from the native emitter’s
actual directive. `Debug.sourceLine` separates the decimal line field
from a path containing colons. `Debug.readPath_quote` recovers every
character of an escaped C path. `Debug.sourcePath_mapped` records the
first matching directory mapping and its relative path. `Debug.issuer`
identifies the shared source declaration and physical row for an observed
Reference fault and an emitter processing the same worker and PC.

`Debug.Optimization.source` traces every selected worker back through
`Lowering.prepare` with arbitrary optimizer options. Every field of its
declaration besides the private symbol comes from one input declaration.
Context clones retain the entire body array, lexical name and definition
site. `Debug.CallPruning.calls` proves that pruning keeps a subsequence
of declarations in their original order.

`Debug.Export.compiled` and `Debug.Export.direct` start with the file
loader and an export from `Compiler.exporter` or `Core.renderExport`
in stepping mode. Every ordinary optimized worker has a stream in
the returned C unit. `Stream.placement` locates every retained PC
at a unique emitted block. Private parallel calls share the block
of their owning launch. The proof recovers the original rows of
both the instruction and the associated debugger marker. Across access
rewrites, constant propagation, context clones and call pruning,
`Optimizer.SourcePC` proves that a fault or successful return refers
to the identical instruction at its pre-optimization PC.
`Stream.fault` locates each retained fault in the original captured
module and identifies its marker and block for every emitted variant.
An explicit fault is always outside those private calls.
`Stream.literal` reads the final marker as the remapped source path
and exact physical line, given standalone Core files and no selected
reachable structural-key operand. `Receipt.worker` covers both debug
modes and includes the helper-level markers for native leaves and
direct resident edits. These claims concern the supplied C text.
The subsequent compiler and debugger determine machine addresses.

`Debug.Unit.compiled` follows every selected worker through the final
C unit under both native debug modes. Each native leaf or optimized
resident edit marks its helper’s physical lines at the input declaration,
then resets the source location. For workers emitting instructions, the
selected variants are nonempty. Each retained PC outside a parallel
region has the same index as its actual merged block. The final C text
contains its independently decoded directive immediately before the
complete block for each choice of target features. Invalid coordinates
use the generated-source marker. `Debug.Unit.prepared` specializes this
result to stepping and valid source rows. `Debug.Rendering.locateText`
also tracks the marker on every physical line of a literal expansion.

`Linking.execution_iff` refines `Link.outcome` for an ordinary
link certificate and arbitrary provider. The linked graph returns
the same ordinary result, or reports the message obtained by looking
up the relocated source fault's worker and PC. `Linking.stock`
pairs the actual stock executions at equal fuel, including errors,
returns, and the source and target activations of a fault. Under a
move certificate, `Linking.reports` transports every fault through
both specializations in either direction. `Linking.Route.instance_`
identifies its renamed typed instance. The caller chains correspond
under the same renaming, with identical active slots, provider state,
and memory before and after unwinding.

`Diagnostics.check` extends a whole-program translation with a location
check at corresponding fault PCs. `Certificate.execution_iff` preserves
the exact ordinary return or fault diagnostic, final memory and provider
state in both directions. It also applies to generated faults when the
expanded and selected locations agree.
-/
