-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Certificate
import ViveProofs.Libraries.Authored.Behavior
import ViveProofs.Libraries.Authored.Module
import ViveProofs.Libraries.Authored.Boundaries
import ViveProofs.Libraries.Authored.TextViews
import ViveProofs.Libraries.Authored.TextConstruction
import ViveProofs.Libraries.Authored.Characters
import ViveProofs.Libraries.Authored.Unicode
import ViveProofs.Libraries.Authored.UTF16
import ViveProofs.Libraries.Authored.Compacting.Fill
import ViveProofs.Libraries.Authored.Cloning
import ViveProofs.Libraries.Authored.Within
import ViveProofs.Libraries.Authored.Joining
import ViveProofs.Libraries.Authored.Decision
import ViveProofs.Libraries.Authored.DequeProtocol.Family
import ViveProofs.Libraries.Authored.DequeProtocol.Projected.Execution
import ViveProofs.Libraries.Authored.DequeFilter.Family
import ViveProofs.Libraries.Authored.DequeTransfer.Family
import ViveProofs.Libraries.Authored.Separator
import ViveProofs.Libraries.Authored.MutableRing
import ViveProofs.Libraries.Authored.FixedRows
import ViveProofs.Libraries.Authored.Cursors
import ViveProofs.Libraries.Authored.Chunks
import ViveProofs.Libraries.Authored.ConsumingVector
import ViveProofs.Libraries.Authored.DrainingVector
import ViveProofs.Libraries.Authored.SplicingVector
import ViveProofs.Libraries.Authored.Deduplication
import ViveProofs.Libraries.Authored.Boxed
import ViveProofs.Libraries.Authored.Linked
import ViveProofs.Libraries.Authored.LinkedOwned
import ViveProofs.Libraries.Authored.LinkedRemoval
import ViveProofs.Libraries.Authored.LinkedSequence
import ViveProofs.Libraries.Authored.LinkedExtract
import ViveProofs.Libraries.Authored.LinkedTransfer

/-!
# Authored Core library contracts

From `proofs/lean`, run `lake env lean --run tools/CoreLibrary.lean` for a
JSON line per file in `core/std` and `core/std/native`. Pass explicit file
or directory paths to select a smaller set. For example, the following
command inventories the raw UTF-8 provider.

```sh
lake env lean --run tools/CoreLibrary.lean ../../core/std/utf8_core.vive
```

`discover` replays a captured Core file and its imports.
`Inventory.admitted` identifies its compiler result, and `exact` identifies
each public declaration in its root and the matching projected signature.
The signature gives type parameters, loan origins and each slot’s
occupancy on entry, success and ordinary refusal. `covered` proves that
every declaration receives at least one query. The default examples use
words for generic parameters, declared floating widths, or explicitly
listed method bindings. A client can choose other types with
`Inventory.query`.

For a concrete client and its imported declarations, run
the following command.

```sh
lake env lean --run tools/CoreLibrary.lean --client ../../core/bench/slice-bound-sort/owners.vive natural_residents
```

`Inventory.inModule` focuses the public inventory on one origin
in the admitted file closure, retaining the entire program and
its method bindings. `Client.Root.capture` selects the original
caller with `prepareRoots`. `Client.Root.lookup?` finds a requested
type tuple in that selection. `Installed.ordinary` identifies the
original module, source name and type arguments. `Installed.dispatch`
identifies the method-table result, which may be a client-private
implementation. `Client.Root.rows` reports imported instances by
the recorded type tuples. `Installed.exact` shows that a method
row also has an explicit binding for that tuple or a matching
request in a selected named caller. `Inventory.authored` identifies
the spelling through the importing file's name table. `Client.Root.link?` relates an instruction reader’s
callee to its public declaration and concrete method dispatch.
`Client.issued` recovers the certificate for the reported worker.
`Client.Certificate.returns` establishes a finite functional
return in the original caller’s graph for any modeled input.
The `instanceExecution` field uses one shared interpretation of the
client’s graph. `Client.execution_issued` supplies the instance proof
for the particular installed binding. `Client.Installed.Instance.original`
traces the instantiated instructions to that binding’s admitted
implementation in the captured closure. The response equivalence
below applies at the installed worker with the client’s own provider.
The inventory describes workers available in that graph. Runtime
branches determine which of them execute on a particular call.

Use `certifyModule lib` to obtain all registered functional
certificates for an entire inventory. `Requests.withTypes lib`
accepts a function choosing one type tuple per declaration.
`Module.instances` gives the exact requests in their original
order. `Module.every` associates each public declaration with
a certified row, and `CheckedRow.issued` identifies its rule in
`lib.rules` and the ordinary selected worker from the batch.
An unsupported model or a failed admission retains its diagnostic.

An ordinary root uses the original checked program. For a generic
instance, `prepare` adds a caller with the instantiated parameter types
and the declaration’s two exit frames, then checks the augmented
program. `Selected.picked` identifies the resulting graph through the
compiler’s ordinary root reader. `Selected.forwarded` identifies the
worker named by the caller’s sole call.

The `functional` field checks an independently specified API contract
on the selected instance.

| Status | Meaning |
| --- | --- |
| `proved` | The rule gives its input domain, success, refusal and frame effects. `issued` obtains the actual certificate. `Certificate.returns` proves a finite serial Reference return satisfying the model’s postcondition. A `counted` guarantee gives the exact result and memory within `fixed + rate × units` instructions via `Certificate.executed`. |
| `open` | Selection succeeded. The inventory retains the signature and worker identity, with the independent model still open. |
| `selectionError` | The request retains the diagnostic from checking its caller or selecting its graph. A generic method can require an implementation from the consuming package. |
| `mismatch` | A registered model exists. Its reader could not establish the contract on the selected worker. |

A `postcondition` guarantee specifies the input and a predicate on
the ordinary exit, output slots and final memory. The proof produces
a successful finite execution satisfying that predicate. Its report
omits the fixed and per-unit instruction counts. `Inventory.rules`
uses the actual declaration table for source-dependent contracts.

`Authored/Catalog` contains the model registrations. Use `Rule.certify`
with a query from `Inventory.query` to retrieve a typed certificate for a
particular model. `Catalog.project` uses `Adapter.Layout` to specify a raw
exit frame in terms of a sequence model. The layout selects the tag,
owner and scalar payload, including loans and record fields. Its reader
checks the actual selected worker against that frame and the model’s
post-memory for every input. `checks/Authored.lean` exercises both the direct and
generic routes on captured source. `Standard.certify` checks the Surface
facades with their public result tags and calling conventions.

The contracts in `Vive.Core.Reference.Library.Collection` take an
`Input` assigning named words, arbitrary values and typed storage to
the fields of a declaration. `Input.bind` supplies a buffer, sparse
allocation, shared subarray or consuming compaction cursor. A model
selects an ordinary outcome from these inputs and specifies every
returned slot and release. Its selected worker must realize that
contract for **every** assignment. A query can instantiate the source
with records or owners as well as words. The report identifies the
particular type tuple checked.

For `slots.move` within one sparse backing, `moveSlot` transfers the
complete resident from an occupied source to a vacant destination.
Either position can refuse the move, leaving the original frame
unchanged. `Mutation.Target.exact` covers both results with the
same occupied count and memory.

`Sequence.sub_exact` and `split_exact` give absolute descriptor endpoints
for the original backing array. `Iterator.skip_exact` and `step_exact`
identify the indexed loan and the next interval for an anchored iterator,
and `Window.moves` gives its remaining length. `Handle.retain` and
`dispose` describe both outcomes of empty-only release, including the
order of auxiliary releases. These laws use natural-number bounds when
converting stored words to positions. The raw rules provide each exit
frame even when a caller supplies invalid endpoints.

For the two-ended chunk iterator, load `core/std/slice_chunks.vive`
and call `ChunkFamily.certify` with its inventory, element type and
exact-width flag. The result retains the source queries and proofs for
both orientations and both step procedures. `Family.traversal` starts
with the actual returned token. For any mix of front and back calls
long enough to exhaust it, the emitted windows account for each
position of the starting interval exactly once. `Chunks.remainder_exact`
identifies the fixed excluded portion of an exact-width partition.
`Rows.create_exact`, `row_exact` and `Grid.cover` describe indexed
rows and their remainder. `Sliding.step_exact` identifies the window
at each legal start of an overlapping traversal. The ranged mutable
owner satisfies `Take.create_exact` and `Take.close_exact`.

For allocating constructors, use `Catalog.Allocation.tree`, `list`,
`vector`, `text` or `row`. Each rule returns a certificate for a
`Construction.Plan` defined using natural-number counts. Its preflight
checks the representable arena size, row-width product or byte
capacity. `Text.least` identifies the least eight-byte aligned size
at or above the requested byte capacity. `Bundle.firstDenied`
identifies the longest granted prefix. `Plan.acquired` identifies
the published owner and each charge. `Plan.refused` gives the exact
input frame and original outstanding capacity after any refusal.
`Bundle.rollback` identifies the final memory after a denied request,
including its attempt index and newly released word owners in reverse
acquisition order.

For populated vectors, heaps, byte vectors and strings,
`Catalog.Capacity.reserve` and `shrink` certify `Capacity.spec`
for arbitrary resident values. Inputs have a representable capacity
at least as large as their length. Byte backing has its aligned
size. `next` computes the destination using natural counts.
`invariant` preserves the bounds, and `denied` shows that refusal
retains the owner and records exactly one attempt if preflight
succeeded. `Boxed.certify` binds all three procedures in
`core/std/boxed_slice.vive`. Its `Family.roundTrip` gives the
actual input and output frames of successful boxing, a shared
view and a transfer back to a vector, with the same items and
capacity trimmed to length.

For `list_contains`, `Membership.rule` uses the source record table
and the selected key type. `Membership.completes` checks the
forward link address and the generated equality worker.
On a represented list with operands ready for the declared key
plan, the returned bit is one exactly when some logical item
has the query’s key stream. The caller retains both shared views
and the same memory.

For endpoint operations, `Linked.lifecycle` checks the constructor
and the public push, pop, reserve and clear procedures at a chosen
element type. `Lifecycle.session` follows any finite command
history after successful construction, including refusals.
`Command.sequence` describes its logical contents using just
the operations, their success flags and the input values. Every
returned arena has a managed directory with valid reciprocal links,
a distinct free chain and a vacant unused suffix. `Lifecycle.reuse`
proves that a push immediately after a successful pop reuses the
same handle without allocating. `cleared` gives the exact sequence
of disposals in front-to-back order, retaining the allocation for
refill. Cursor insertion preserves the focused handle and can
insert on either side or at the exhausted sentinel.

For a linked list, `Linked.certify` checks the procedures in
`core/std/linked_list.vive` at the requested element type.
`Arena.Represents` associates a logical sequence with its resident
slots and two links per node. It admits noncontiguous and reused
handles. `Family.traversal` follows any sequence of front and back
calls and reads the remaining count from the returned token.
`Family.complete` identifies every node exactly once on exhaustion.
`Family.afterReserve` preserves that traversal through a successful
or refused reservation. `Family.retry` handles a denial injected
at the second allocation with budget for both. The first call
retains its enlarged link array, and retrying under the same policy
obtains the entries with one further attempt. `Navigation.roundTrip`
checks cursor creation, current-item loans, arbitrary direction
changes and recovery of the owner. Moving past an end yields a
persistent exhausted focus.

`Linked.mutating` selects the mutable iterator family. In each
successful step, the visitor owns a list with one vacant slot,
and the caller receives that slot’s former occupant. The next
call fills the same slot. `Mutating.prefixResult` allows arbitrary
replacement values and early close, retaining the original
unvisited segment. `Mutating.map` proves that a complete walk
returns the pointwise replacement of the original logical list
in its original order, for any mix of ends. `identity` recovers
the exact initial arena when each item is returned unchanged.

For consuming iteration, call `Linked.consuming` on the inventory
of `core/std/list_into_iter.vive`. The model unlinks each yielded
node and places its handle at the head of the free chain.
`Consuming.stop` gives the exact sequence of survivors and their
retained arena. `premature` composes an unsuccessful release
with successful recovery. `complete` transfers every original
item exactly once and releases the empty arrays, including the
word-owner receipt. `Arena.remove` proves that reconnecting the
two neighboring links preserves the list representation after
deletion at any position. `Consuming.directory` gives the entire
free chain for a managed arena. Its head segment contains the
transferred handles in reverse order, followed by the original
free chain.

For lazy extraction, `Linked.filter` binds the scanner and both
ways to settle an active visit. `Filter.stop` returns the ordered
filter-map of the processed prefix followed by the original
untouched suffix, while the history records each removed item in
order. `complete` identifies the final surviving sequence.
`suspended` allows early recovery with an edited current item
through `list_visit_close` and `list_cursor_close`.

For transfers between lists, `Linked.division` checks
`list_append` and `list_split_off`. `Append.concatenates` gives
both surviving sequences on either exit, and `Split.parts`
identifies the prefix and suffix on success. The selected helpers
reserve capacity before moving items. Their instruction budgets
are linear in the shorter input or partition. After a successful
split, `Division.roundTrip` proves that appending the two pieces
under the same policy succeeds and restores the original sequence
with an empty donor and the same allocation ledger.

The raw `structural_keys` workers in `Structural.registry` fold
the key stream from any initial word, compare keys in their
declared order, and test equality through a bit or the return
status. An owner contributes its length followed by its words to
the fold. Its ordering is lexicographic by contents. `Structural.agreement`
proves that owning and borrowed comparisons return the same
three-way code from arbitrary initial values of the result slot.

For `slice_match` and `slice_search`, `Catalog.SliceSearch` uses
the key declared by the selected element type. `Slices.Contains.First`
identifies the first match on an unsorted window or excludes every
position when the result is absent. `Slices.Edge.Matches`
specifies prefix and suffix agreement in the window. Stripping
returns the exact remaining subrange on success. The binary bounds
always lie between zero and the window length. On a sorted window,
`Slices.Bounds.Answer.partition` identifies the insertion index,
and `Slices.Binary.Answer.first` and `.member_iff` identify the
first match and its presence bit.

`VectorSearch.run` follows the selected vector slice constructor and
search worker. It refuses invalid window endpoints and preserves both
shared views and memory. The slice result becomes an absolute vector
index by adding the window start. `VectorSearch.Operation.absolute`
places that sum between the two endpoints, inclusive.

For mutable resident slices, `Catalog.ResidentSort` checks stable
sort, unstable sort and rank selection against the declared key.
All three preserve complete residents and confine movement to
the requested interval. The stable sort models both scratch
allocations and the fallback after denial. `Catalog.RowsByKey`
checks the three vector workers over key-value pairs, including
their stable permutation plan. `Catalog.ViewSort` checks mutable
byte-backed records at the declared layout and stride. Its
`IndexedSort.Outcome` accounts for unreadable elements and
identifies when the operation succeeds. For cached keys with
supplied methods, `Resident.Cached.certify` captures the selected
projection and settlement workers. `Cached.Header.correct`
uses their method contracts to establish the scratch ledger,
projection history and settlement of the acquired keys.

For `byte_io`, `ByteFields.certify` pairs each packed reader and
writer. `Family.readback` recovers a representable word after
writing it at any backed offset. `Family.restore` restores the
full memory after reading and writing back the observed value.
`Reference.Library.ByteIO.Field.decode` and `.edit` specify the
actual bytes of all eleven primitive layouts by their base-256
digits. `ByteIO.accepted` gives the width and range checks.
`Signed.sign` interprets a signed halfword as a full signed
word. `ByteFields.Match.found` characterizes byte-pattern matches
at a supplied offset, including the empty pattern at the end.

`Cursors.certify` checks a byte cursor, fork, commit, length,
front and back peeks, and consuming reads. `Cursors.Family.trial`
proves that an arbitrary history of such reads on a forked cursor
can be committed. Each endpoint moves by the sum of successful
consuming widths at its end. `ByteCursor.Request.read_bytes`
identifies every returned byte in the original view.
Opening a bit cursor scales the byte extent by eight and checks
representability before forming the interval.

`BytePlane.Shape.valid_at` verifies the physical address of an
indexed row for either sign of pitch. `Shape.project` identifies
the exact logical or padded view after validation, for read-only
and mutable planes. A zero-width readable row retains the backing
pointer. When a zero logical width crops a positive readable
width, it retains that row’s base.

`Catalog.DenseTransfer.certify` selects vector append and split
at any admitted element type. Splitting retains the prefix in
the original allocation and acquires a buffer for the suffix.
`Family.roundTrip` shows that rejoining the parts of a successful
split restores the original vector and empties the suffix, with
zero additional allocations or destruction. Both operations have
instruction budgets linear in the number of transferred residents.

`FixedRows.certify` checks construction, row validation, push,
length, lookup and flattening at the requested width marker and
resident type. `FixedRows.Family.session` identifies the table
as the ordered sequence of rows accepted by the supplied policy.
A refused push retains both input values and the held capacity.
Lookup recovers the indexed row and flattening yields the
concatenation of the rows, including when every row is empty.
`Collection.Fixed.Width.exact` specifies both binary width
constructors with their exact representability checks.

    `Construction.EmptyDeque.exact` gives the derived zero deque
    length, capacity and head zero, with no allocation attempt.
    `MutableRing.Family.session` connects each old element and its
    replacement through the unique vacant bucket of a deque. The final
    ring preserves its capacity, head, length and all untouched residents.
    `Collection.Ring.State.bounded` gives the number and uniqueness of
    visited indexes under arbitrary choices of ends. `State.fixed`
    preserves both physical run lengths for indexed edits.

    `DequeFilter.Family.session` connects the seven retention workers
    for any prefix of keeps, omissions and replacements. The recovered
    ring contains the kept values followed by the untouched originals
    in logical order. Early close takes at most seven Reference
    instructions plus eight per original moved across a gap.

    `DequeTransfer` covers the checked append and split workers for arbitrary residents,
    including capacity selection, refused allocation and every move
    between the two circular backings. `Family.restore` appends a
    newly split suffix back into the prefix. This recovers the original
    ring and leaves the suffix allocation empty without further growth.

    `DequeKeys.Member.run` follows the checked calls to split the deque
    and search its two physical runs. It returns 1 exactly when a logical
    resident and the query have equal structural key streams. Both views
    and memory survive the search, including a hit after the wrap.
    For ordered queries, `DequeKeys.Bounds.Answer.partition` gives the
    lower or upper bound when the logical sequence is sorted.
    `DequeKeys.Binary.Answer.member_iff` connects the match bit to
    membership under the same key traversal. `Slices.Bounds.Match.first`
    identifies the first equal key even across the wrap. Without a sorted-input premise,
    the position is in range or at the end and the bit tests that position.
    `DequeProtocol.Scan.Valid.probe` identifies the logical resident
    behind each caller-driven query. On a wrapped deque, the search
    begins at the first resident in the second run. Each accepted reply keeps
    the interval in bounds and reduces the remaining step bound. An invalid
    comparison code leaves the pending role available for correction.
    For fixed, sorted comparison replies, `DequeProtocol.Family.search`
    follows the five checked workers through the final query. An equal
    resident at the wrap wins immediately. Otherwise the search returns
    the last equal index or the insertion point. `Family.partition`
    identifies the length of a prefix of nonzero predicate replies.
    `DequeProtocol.Projected.inspect` recognizes both projected searches
    on the client's installed graph, including the declared key comparison.
    `Projected.executes` establishes the exact return and memory effects
    under `Projected.Premises`. The client supplies execution proofs for
    its policy transitions and any settlement callback. `Projected.selected`
    gives the same sorted-search result for stable keys. `Projected.refused`
    locates a failed projection or settlement on a live resident.

    `Splitting.Family.session` proves that every returned part is a loan
    of its exact interval between delimiters. The uncapped sequence is
    unique in original order for any choice of ends, including empty
    parts. The last capped part retains the whole surviving interval.
    `Splitting.Equal.result` proves that the direct key-based operation
    computes the same turn as the caller supplying declared equality.

    `Searching.Family.search` proves that caller-supplied, ordered
    comparison replies find the last matching index or the exact insertion
    point. `Family.partition` returns the first false position of an
    initial segment. Every probe loans its actual original resident, and
    an invalid order leaves the pending role available for correction.
    The projected key method uses the selected structural comparator.

    `Catalog.Numbers` binds the numerical IEEE order, binary16 and
    bfloat16 conversion laws to the complete public slots of each
    selected worker. `Numbers.kept` checks the input projections through
    nested calls. `Numbers.Unsigned.build` additionally proves the
    result slot stays vacant on a refused floating conversion.
    `Numbers.Rows.Windows.output_map` states the exact bfloat16 conversion
    of each original little-endian input field and confines all writes to the
    destination. The selected loops check both lengths before the first
    write, and the imported wrappers have the same contract.

    `Joining.Family.session` proves that the concat and join roles lend
    the original sequence in row order. A separator occurs between
    every adjacent pair, including empty rows. Arbitrary prefixes can
    be recovered, with full completion after the last resident.
    `Joining.Direct.result` proves the typed join constructs that same
    sequence by copying rows or repeating the separator. The sizing
    worker checks the mathematical length before the sole request.

    `Copying.Within.Family.session` fixes the interval of the original
    vector before reserving the suffix. Each loan observes the corresponding
    original resident even after appending caller-supplied clones.
    `Cloning.Within.Copy.spec` appends the complete interval directly.

    `Copying.Family.build` gives the exact loan, result of appending a
    caller-supplied clone, cancellation, and partial recovery at every
    prefix after reservation. `Copying.Family.replacement` relates equal
    source and destination offsets and restores the untouched residents
    on close. The selected `Collection.Cloning.Repeat` loop concatenates
    complete source windows after checking the product and allocation.

    `Editing.Retain.Family.session` and `Editing.Fill.Family.session` connect
    the selected methods to a scan over a half-open interval. Every settled
    visit preserves the retained prefix and untouched suffix. Retention's
    `Family.filter` proves stable filtering by an arbitrary predicate.
    Fill's `Family.seeded` uses the original seed for the last replacement.
    `Collection.Compacting.Words.Fill.exact_index` specifies each resident
    after the direct word loop, including preflight refusal.

`WideText.Family.convert` gives the exact UTF-16 encoding of
a checked UTF-8 substring at every client step. A supplementary
scalar emits its high surrogate and keeps the low surrogate
in the iterator for the next call. Cloning retains that pending
unit. The reported remaining count lies between the unread byte
count divided by three, rounded up, and the unread byte count,
adding one to each bound when a low surrogate is held.
`WideText.UnitFamily.roundTrip` covers all 16-bit code units,
including unpaired surrogate values, on both direct and borrowed
readback.

`Unicode.Family.roundTrip` checks the scalar constructor,
reader, UTF-8 encoder and whitespace predicate. The constructor
admits exactly U+0000–U+10FFFF excluding surrogates. The
left-aligned field is the shortest scalar encoding with zero
padding, and its declared width and value decode exactly.
`Unicode.Family.reencode` takes a scalar yielded from either
end of the character iterator and recovers its original bytes
and width through the selected encoder.

`Characters.certify` checks the owner’s character iterator
constructor and the indexed and unindexed methods in both
directions. `UTF8.Characters.Spells` partitions the original
view into unique Unicode scalars with absolute byte offsets
and widths. `Characters.Family.iteration` gives a finite
selected-worker execution at each step for every history
of directions. The values taken from the front, the unread
scalars, and the reversed values taken from the back
reconstruct the original sequence. Successful indexed steps
return the first byte’s offset relative to the initial view.
After exhaustion, both directions retain the empty cursor.

`TextViews.owned` checks the imported string constructor and
the shared view interface together. `TextViews.Maker.created`
establishes that construction succeeds exactly on a valid
UTF-8 sequence of representable capacity whose allocation
request is granted. The string carries the original bytes
and costs the least backing capacity divisible by eight.
The opened view can use the same scalar-boundary and substring
theorems as borrowed bytes. `ByteCopy` also proves ordinary
buffer copying, byte-vector copying and zero initialization,
including the current `BufferRepeat.Zeroed` worker and its
constant bound of six Reference instructions.

`TextViews.borrowed` connects UTF-8 validation to the shared
view returned from arbitrary bytes. `TextViews.certify` also
checks the corresponding string views over owned octets.
`TextViews.Family.access` gives the exact result of a boundary
test, byte read, substring and split on any valid interval.
`CheckedView.parts` identifies the accepted boundaries as
precisely the cuts yielding two sequences of shortest Unicode
scalar encodings. `CheckedView.child` composes checked
substrings, including their shifted backing offsets.
`UTF8.Views.transferred` gives validity of the exclusive substring
acquired by `utf8_string_get_mut`. The collection reader tracks
initialized octets in the active interval and proves packed
reads against the original array after a subrange is opened.

`Boundaries.certify` pairs the workers of `slice_chunk_by` and
`slice_split_inclusive` with their respective predicate protocols.
`Boundaries.Family.partition` proves that an arbitrary decision
function on indices and observed residents gives a unique sequence
of maximal groups in source order. Choices of end may vary on
every turn. The trace gives each neighboring pair or single
delimiter to the caller, includes its reply, and returns the
original shared descriptor for each completed part. Probing a
finished scan and publishing an unfinished scan both retain the
role on refusal. `Collection.Boundary.Segments` states that the
parts are nonempty, meet end to end and have cuts exactly at
their boundaries.

The `instanceExecution` field relates the requested source method
to its selected Reference worker. For example, run the following
command to inspect the natural-order slice sorts, including their
exclusive workers and generated key comparisons.

```sh
lake env lean --run tools/CoreLibrary.lean ../../core/std/slice_natural_order.vive
```

`Instances.issued` retrieves the certificate for a proved row.
In `Vive.Compiler.Correspondence.Selection.Instance`,
`Certificate.resolves` identifies the implementation and its type
arguments using the independently checked library’s binding table.
`Certificate.implementation` identifies its named declaration,
instantiated body and actual selected worker. The interpretation
substitutes the concrete types, resolves calls, and checks the
structural key library in isolation. Every participating worker
comes from the admitted input or the generated key definitions.

`Certificate.response_iff` gives both directions of finite invocation
for every initial frame, memory, policy and provider. Both sides have
the same ordinary exit, complete returned slots and post-memory.
An explicit fault unwinds to the same memory. The provider starts and
finishes in the same states, which may include a history of requests
and replies. For a native entry the provider supplies the response
directly.

`Instances.behavior` gives the set of possible outcomes, including
a finite result, a blocked prefix and an infinite execution.
`Instances.observed` proves this set is inhabited for every input.
A provider can be partial or nondeterministic. A missing reply can
block a live call, and divergence requires one consistent infinite
run. At a native entry the supplied relation describes a single
external action. `Instances.selected` equates the entire set for
the instantiated source and the selected worker. Any property of
all possible results, including termination of every run, transfers
in both directions. `Instances.workers` gives this result for every
worker of a validated `Surface.Selected` program, including private
callees and generated key procedures.

The nested `namedExecution` verdict compares the original named
procedure’s raw Reference instructions to the selected worker.
`Instances.named_issued` and `Instances.named` give the same
behavioral equivalence starting at the original named procedure.
In `lockstep` mode, `Link.Instances.Certificate.run` also equates
serial results at each budget, including the text of an explicit
fault. Errors agree in full when native callees retain their names.
In `aligned` mode the interpretation accounts for control transfers
that change the instruction count. Raw instructions that require
type-directed lowering, such as generic key comparisons, can give
an open nested verdict with a proved instance interpretation.

The `specialization` field describes a closed formula. `Closed.infer`
reads the named procedure from `Inventory.checked` before specialization
and derives a candidate decision tree over its public inputs. Its leaves
give the full output frame and ordered memory effects. Arithmetic in the
tree uses the indicated word operators. `window(data, start, count)`
uses positions relative to the supplied descriptor. `present` checks
occupancy, `inside` checks a subrange, and a null slot is vacant.
An edit such as `takeSlot` or `replace` produces a success flag,
a revised storage value (`.table`) and the displaced value (`.item`).
Nested expressions retain the exact state from each preceding edit.

`Closed.issued` recovers the certificate underlying a positive report.
The certificate rechecks the tree on both the named graph and the
specialized graph. `Closed.Certificate.preserved` proves that both
return the tree’s exit, every declared output slot and the entire final
memory, given the respective sufficient instruction budgets. Inputs
range over assignments to the displayed fields with arbitrary memory
and policy. Sparse counts agree with physical occupancy, and slice
endpoints lie within their backing. `Certificate.evaluate?` decodes
concrete slots and evaluates the tree directly, returning the effect
with proof that both workers produce it.

The named graph is the result of Core admission. The selected graph
comes from the ordinary root selector and, where needed, the concrete
forwarding client. The specialization reader follows finite acyclic
instruction paths through ordinary calls. Open results retain the
first unsupported operation or path. The `functional` rule checks the
declared mathematical operation, including loops with family-specific
invariants. Both readers state their results about the serial Reference
machine.
-/
