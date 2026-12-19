# Checked library declarations

The compiler can answer three questions about a library without building
or running a native executable. Choose the query by the decision you
need to make.

| Question | Query | What to read |
| --- | --- | --- |
| Who owns a cursor if closing it fails? | [`declarations`](#query-a-file) | The `err` bit on the cursor formal in the public interface. |
| Could I pop an item here while a reader holds a reference? | [`./dev inspect`](#inspect-a-call) | The incoming slots and the admission result of each proposed edit. |
| Which guarantees apply to this exported procedure? | [`./dev coverage`](#check-proof-coverage) | A verdict per proof, with assumptions or the first unsupported site. |

Use the [Core toolchain](../README.md#try-it). Run `lake` commands from
`core/` and `./dev` commands from the repository root. For a client consuming
a published package, use its [package interface](packages.md).

## Query a file

From `core/`, ask what a client of the [cursor library](../examples/resource/cursor.vive)
can see. Then ask what a procedure in the [importing module](../../surface/tests/resources/pair.vive)
can see.

```sh
lake -q exe declarations examples/resource/cursor.vive
lake -q exe declarations --within ../surface/tests/resources/pair.vive
```

The first reply has four public cursor procedures. `nominals` includes
`Cursor` with `resource: true`, `constructible: false` and empty `fields`.
The library's raw handle stays private. Find `cursor_try_destroy` in
`procedures`, then `cursor` in its `formals`. Its `entry`, `ok` and `err`
bits are `true`, `false` and `true`. Destruction consumes the handle on
success and returns it to the caller on refusal.

A public procedure with `"effects":["spawn"]` requires the caller to have
[worker launch authority](../spec/SPEC.md#worker-launch-authority), even if
the selected implementation never launches. The bound leaves both exit masks unchanged.

| Invocation | Scope of the JSON reply |
| --- | --- |
| `declarations FILE` | Declarations published by the file, including its explicit re-exports. |
| `declarations --within FILE` | Lexical view inside the file, including private declarations, qualified imports and local selections. |
| `declarations --snapshot FILE...` | Resolved entry path, loaded source texts and the public `interface` checked from those exact texts. Use this when an editor needs both the source and its declarations. |
| `declarations --sources FILE...` | Resolved entry path and loaded source texts. This mode stops before checking the interface. |

A checked interface includes the same public template checks as `vive run`.
If a report omits a selected input, `--sources` can still return the
texts for editing.

To run or inspect a re-export, use the name published by the entry file.
For `pub import "step.vive" (increment as next)`, select `next` with
`nativeC reference`, `vive run`, `vive ssa` or `vive coverage`. The SSA
listing uses the original worker's identity. For a procedure taking exclusive
slices, `ssa` and `coverage` select the bounded worker behind the declaration.

Declarations use the selected names throughout the procedure, method and
requirement rows. If several names denote the same type, references use the
shortest one, breaking ties alphabetically. A type reached only through an
alias, a signature or a visible field keeps its defining identity. Its shape appears
in `nominals` so a reader can follow the reference.

For example, `lake -q exe declarations --snapshot std/utf8.vive std/byte_order.vive`
checks the two libraries together. When you supply several files, `roots`
lists their canonical paths in command order and `entry` names the first one.
The loader preserves each file’s private scope and includes each dependency
once in `sources`. If a requested import resolves to a different path, both
queries also return `aliases` as ordered `[requested, selected]` path pairs.
For example, a symlink can switch between two already loaded files without
changing `sources`. Compare `aliases` as well when checking freshness.

The snapshot combines the public interfaces of the listed roots. If two
roots publish different declarations under the same name, give them
distinct names with `pub import` and `as` in one entry file.

When a typed module uses namespace directories above its own folder, the
queries include those base directories in `moduleRoots`. To relocate the
files, keep their paths relative to those directories. For example, a provider
called `maths.numbers.root` can import its sibling `maths.numbers.leaf`
by name if both files keep their `maths/numbers/` prefix.

All modes write one JSON object on success (exit 0). In checked modes, a
parser or checker rejection anywhere in the linked program, even in an
imported private body, exits 65. File or import I/O failure exits 1, and
invalid usage exits 2. A failure produces a diagnostic on stderr. Frame
diagnostics use `file:line` for the defining source, including imported
[layouts](protocol-obligations/README.md). If an argument cannot grant
an edit or a take, the diagnostic names the call as written and points
to the relevant declarations. For an [imported family](../../surface/tests/resources/nominal-views/README.md)
the read-only input may be declared in the family’s file. Use the exit
status of the executable to decide whether a reply is available.

For one query from an empty build cache, the interpreted driver needs only
the declaration module.

```sh
lake build Vive.Core.Declarations
VIVE_LIBRARY_ROOT=.. lake env lean --run tools/declarations.lean examples/resource/cursor.vive
```

When invoking Lean directly from `core/`, set `VIVE_LIBRARY_ROOT` to the
checkout root so the loader can find the standard library.
The Surface query commands supply the location automatically. The first
standard file import in a snapshot locates the library. Later imports in
that snapshot reuse the directory and still resolve each file separately.

For [file queries](../Vive/Core/Declarations/Projection.lean), import
`Vive.Core.Declarations` in Lean. Use `fromFile path` for the public view
and `withinFile path` for lexical scope. For a [stored snapshot](../Vive/Core/Declarations/Snapshot.lean),
import `Vive.Core.Declarations.Snapshot` and use `ofFiles files` to retain
import edges or `ofSource sources` for a list of texts. For a parsed
program, import [`Vive.Core.Declarations.Checked`](../Vive/Core/Declarations/Checked.lean)
and call `ofProgram program`. These three pure queries accept
`(some origin)` to select a module's scope.

## Interpret exit occupancy

A formal's three bits say when its slot has a value. Each exit bit applies
*if control takes that exit*. The four procedures in the cursor library
illustrate why a frontend needs both bits when generating cleanup.

| Procedure | On entry | On `ok` | On `err` | Caller action on `err` |
| --- | --- | --- | --- | --- |
| `cursor_open` | vacant | live | vacant | No cursor to release. |
| `cursor_next` | live | live | live | End of iteration still leaves a cursor to release. |
| `cursor_destroy` | live | vacant | vacant | The handle has been consumed. Retrying would reuse it. |
| `cursor_try_destroy` | live | vacant | live | Keep the handle for retry, transfer or cleanup. |

The checker visits the formals in declaration order and tests each name
against both [exit masks](../Vive/Core/IR/ExitMasks.lean). For a few
queries, it searches the lists directly. For many, it builds a set for
each exit. The [membership proof](../Vive/Analysis/Membership.lean)
shows that both lookups agree. [SSA](../Vive/Core/SSA/Signatures.lean)
uses the same masks to build call signatures and select the slots an
exit reads.

For the physical slot's type, the
[signature reader](../Vive/Source/Signature/ResultTypes.lean) gives an
explicit input type precedence. For a bare slot it looks for the first
non-vacant type annotation on that name, searching `ok` before `err`.
Layout inference, header checking, assignments and call destinations use
this rule. The independent frame reader uses it for declared ports too.
In a [simultaneous assignment](../tests/integration/source_forms/logical_calls/declarations.py),
a slot typed only on error keeps that type. A vacant slot with no type
annotation can receive a word in the same assignment. Physical
call results and signature display use it for bare live exit names. A
written storage type keeps its spelling and inherits any required loan
origin. For logical results the display also infers loan origins.
When several slots need a lookup, the reader indexes the annotations once
per pass. Lean proves that the index preserves the direct search result.
The [delimiter reader](../Vive/Source/Delimited.lean) compares individual
Unicode scalars. Its proofs establish the same fields and leading markers
as string splitting and prefix comparison, including empty fields.

In an indented physical procedure, each exit lists the slots that
must be live. For `ok(=, low, high)`, the assignment `low, high = 1, 2`
fills both outputs. Use `return` to succeed or `fail` to refuse.
With `val a:bool val b:bool`, `bool-eq a b ?` continues when the
values are equal and refuses otherwise. Both inputs remain unchanged.

When displaying a bare exit name, `Signature.exitFields` takes the type
from the first matching formal. The
[`exit_names` proof](../../proofs/lean/ViveProofs/CoreSyntax/Protocol/Signature.lean)
shows that filling in the types leaves this list of names unchanged.

When [field resolution](../Vive/Core/Check/PlaceOperands.lean) opens a
product, the [plan](../Vive/Core/Check/PlaceOperands/Plan.lean) records
its parent slot and ordered field slots. Products stay in the order
in which they were opened. The resolver, lowering pass and lexical
reader share a parent index. `Plan.product?_eq` and
`Plan.contains_eq` show that each lookup agrees with searching the
ordered products, including which field list is first.
[Lowering](../Vive/Core/Check/PlaceOperands/Lower.lean)
packs nested children before their parents for a whole-value operation.
Each exit that keeps the product live unpacks parents before children.
The [transfer proof](../Vive/Core/Check/OperandTypes/Planned.lean)
shows that every generated pack or unpack uses exactly the fields
of a product in the plan.

A dotted name can already denote a declared slot. To distinguish it
from fields opened during preparation, the resolver keeps the original
name index. If private inputs or staged results rename slots, it builds
a separate index on the first projected path.
[`Frames.ofBody_eq`](../Vive/Core/Check/Elaboration/Builder.lean) shows
that these lookups agree with reading the declarations directly.

When a call expands a field group, each argument still names one slot.
Ordinary calls and variant-result inference use the same
[operand reader](../Vive/Core/Check/Elaboration/Inputs.lean). It shares a
[name index](../Vive/Core/Check/SlotNames.lean) across calls in a procedure.
The [frame builder](../Vive/Core/Check/Elaboration/Builder.lean) adds
entries as it creates literals, loans and discarded outputs.
`SlotNames.position` proves that the index selects the first slot with
the requested name. [`OperandScope.index_eq`](../Vive/Core/Check/Operands.lean)
shows that indexed lookup agrees with searching the procedure's slots.
A call operand `_` uses a visible slot of that name. If none exists,
it requests a discarded scalar result. In a labelled procedure, the
caller clears that temporary before the call so a back edge can reuse it.
Coverage relocates the positions it records for expressions and implicit
continuations without treating them as control labels.
The argument checker reads the caller's type parameters, lexical owner
and slot array directly. A call with explicit operands skips the list of
implicit argument names. The [correspondence proofs](../Vive/Core/Check/Elaboration/CallStages.lean)
show that name, window and ordinal lookup agree with rebuilding the
declaration from the current frame.

The [Unicode escape proof](../../proofs/lean/ViveProofs/Grammar/ByteLiterals/Unicode.lean)
checks the full hexadecimal value inside `\u{…}`. For instance, `"\u{d8000}"`
encodes U+D8000, even though U+D800 alone is a surrogate. Leading zeros
leave the value unchanged. Once a prefix exceeds U+10FFFF, the reader
can finish checking the spelling without building a larger integer.

The [literal index](../Vive/Core/ByteLiterals.lean) serves two scopes.
Within a procedure, `Locals.bind_eq` proves that equal decoded bytes
reuse the first unlinked descriptor, including its source location.
[`Builder.byte_binding`](../Vive/Core/Check/Elaboration/CallStages.lean)
connects a quoted checker operand to the
[source binding theorem](../../proofs/lean/ViveProofs/Compiler/ByteLiterals/Binding.lean)
and preserves decoding errors.
After checking, [`intern_eq`](../Vive/Core/ByteLiterals/Order.lean)
proves that shared region numbers follow first occurrence in procedure
and local-slot order. Each index stores one payload directly until
a second distinct sequence needs a table. Table lookups compare whole
byte sequences, even when the hashes agree.

The [storage decision](../Vive/Core/Check/Elaboration/Calls.lean) for
an omitted output contains its scalar type. A supplied place can keep
its slot, open a range or reuse a loan descriptor. If multiple
fresh shared view results name the same destination, earlier results use
temporary slots. The last result remains visible.
`CallArgs.issue` applies these decisions in formal order.
[`materialize_keeps`](../Vive/Core/Check/Elaboration/CallStages.lean)
lets a proof establish a frame property for each kind of decision
and carry it through the entire call.
[`Materialization.layout`](../Vive/Core/Check/Elaboration/Materialization.lean)
pairs each physical argument with its operand and formal. For a slot
that existed when the operands were resolved, `Layout.original`
recovers the same index and window bounds at the same position.
The matched view type supplies the stride. A discarded
result uses a whole slot added for this call. A loan can share a new
descriptor and retain the original window.
The checker and [native argument emitter](../Vive/Core/Native/Arguments.lean)
visit each actual and formal together. The [indexed traversal proofs](../Vive/Analysis/Indexed/Monadic.lean)
equate these direct walks with pairing and numbering the inputs first.
They preserve operand order and the first failure.

In a whole-slot call, the checker scans all actuals for each formal
that requires a unique slot. At the fourth such formal, if more than
24 formals remain including this one, it builds a
[count table](../Vive/Core/IR/SlotCounts.lean) for the full call.
[`checkCallArgs_eq`](../Vive/Core/Check/CallTyping/Arguments.lean)
proves that either path returns the same first error as individual checks in
declaration order. The [native planner](../Vive/Core/Native/Arguments.lean)
uses the same counting rule to give repeated scalars distinct addresses
when passing them by pointer. `slotCounts_eq` proves that the table
counts every occurrence, including arguments passed by value, regardless of
its initial capacity.
For a linked call, [`Argument.plainValue_iff`](../Vive/Core/Native/Transfers/Layout.lean)
shows that a whole slot of the exact formal type passes unchanged as a value
precisely when the callee requests a value. Borrowing an exclusive view
as a shared one changes the type and requires a separate descriptor.

The
[permission proof](../Vive/Core/Check/CallTyping/Access.lean) identifies the
exclusive views a shared formal may borrow. For projected arguments, the
[window proof](../Vive/Core/Check/CallTyping/Windows.lean) establishes
`conflict_none_iff`. The sweep succeeds exactly when the operands are
pairwise compatible in source order. `checkWindowArgs_iff` additionally
requires each actual slot to satisfy its formal type.
`conflict_sorted` shows that skipping the sort when starts are already in
order preserves the result of the full, stable sort and sweep.

On refusal, the checker scans the operands in both directions by window
start. Each sweep can identify one participant in a conflicting pair.
The checker takes the earliest participant in source order and looks
for its first incompatible successor. The
[diagnostic proof](../Vive/Core/Check/CallTyping/WindowDiagnostics.lean)
establishes `firstConflict_eq`, which equates this result with searching
each operand's successors in source order. `firstConflict_none_iff`
shows that every refused sweep has a witness. The checker names the
array or buffer supplied at the call even when a temporary descriptor
lends its elements. For example, `frame.rows[0,2]` and `frame.rows[1,n]`
can overlap. The [array field example](../tests/integration/source_forms/logical_calls/windows.py)
shows the diagnostic for that edit. When one binding borrows a field and
then its elements, a later conflicting edit names the view still held
by that binding.

For a byte window retained on a prepared call,
[`Choice.window`](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Transport/Arguments/Index.lean)
recovers the resolved operand at the same position with the same start
and count. A loan can change the slot that supplies the bytes.
For `sourceFramed`, the
[grant reader](../Vive/Compiler/Correspondence/Framed/Grants/Requests.lean)
takes the units of a cut from the receiver in the caller. With an octet
array, `data[..n]` supplies `n` bytes even when the worker reads
three-byte cells. In `data.u24be[..n]` the caller selected the layout
first, so the cut supplies `3 * n` bytes. The
[packed loan example](../tests/integration/source_forms/logical_calls/windows.py)
uses disjoint octet ranges and returns a different view on each exit.
Two arms of a slice choice can lend whole array fields or ranges of
different arrays through the same argument slot. The [grant check](../Vive/Compiler/Correspondence/Framed/Grants/Check.lean)
then verifies each opening at every physical call reached by the
corresponding source invocation.
The frame reader keeps the saved offset and count when it resolves the
parent. If an inner binding shadows the original name, a place alias
still selects the original slot, including its packed cell width.
For a serial argument such as `rows[i].right[j].data.u16be[cut..]`,
the [opening witness](../Vive/Compiler/Correspondence/Framed/Grants/Received.lean)
traces the array projections to the lexical store. It checks each field
and each named or literal subscript, including saved copies and exact
conversions to word. Given a visit at the next use, `Assignment.observed`
recovers a successful assignment whose value is still there. Computed
subscripts rely on the ordinary expression reading.
For a joined or scoped worker,
[`WorkerProjection.Valid`](../Vive/Compiler/Correspondence/Framed/Publications.lean)
checks the same origin when the caller finishes preparing an indexed
array window. This witness ends before the workers receive their loans.
For a direct invocation followed through admission,
[`Route.window`](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Transport/Route.lean)
traces each allocated window to that source operand. The worker's
[read map](../Vive/Core/IR/ReadTypes.lean) can rename word registers
while preserving their types. Literal bounds and formal positions stay
unchanged.

A scoped position also needs its original descriptor. For multiple windows,
admission and [instruction typing](../Vive/Core/Typing/Operands.lean)
index projected formal names only if the callee has a position holder.
[`Proc.projectsPosition_eq`](../Vive/Core/IR/PositionWindows.lean)
proves this finds the same conflict as checking each window against
every formal. In the same module, `CallWindow.byPosition_eq` proves
that the index used by typing and native call planning returns the
first window at each argument position.

When a loan ends, [typing](../Vive/Core/Typing/Frame.lean) checks the
surviving windows. Each [typing environment](../Vive/Core/Typing/Environment.lean)
collects the indices of windows with named origins on first use.
`returnedWindows_eq` proves that reusing this list is equivalent to
scanning the current procedure's slots.

A trap has its own unwind path. Error pairing, cleanup before an early
return and the choice of finalizer belong to the frontend and library.
See the [paired cleanup example](../../surface/tests/resources/cleanup-policy.vive)
and the [independent cursor expectations](../../surface/tests/resources/interface-facts.json).

## Inspect a call

From the repository root, try two alternatives at a [deque read](../bench/sequence-reads/deque_reads.vive).

```sh
./dev inspect core/bench/sequence-reads/deque_reads.vive deque_reads_run line:18 \
  --try 'using last := deque_front(view)' \
  --try 'using last := owned_deque.deque_pop_front(edit q)'
```

Find the site where `call.sourceName` is `deque_back` and look in its `slots` array.
`call.procedure` identifies the linked worker. The slot named
`q` lists `view` in `heldBy`, the live `first` reference has `view` as its
parent and `last` is vacant. Read `trials` in
argument order. The `deque_front` trial has `admitted: true` because a
second read can bind `last`. The pop has `admitted: false` because it would
mutate `q` while `view` borrows it. Its `reason` points to the binding of
`view`. Follow that binding and finish using the loan before the mutation.

The JSON reply includes the authored `source` line and all its lowered `sites`,
including generated cleanup. Use a zero-based PC from `lake exe vive ssa FILE PROCEDURE` (from `core/`) in place of
`line:N` to select just one instruction. For each reachable PC, read the
state **before** that instruction.

- `owners` follows the checked cleanup order. `slots` distinguishes live,
  vacant, possibly occupied and partitioned places. `heldBy` lists immediate
  loan holders. `origin` distinguishes an exact parent, alternatives, a pair
  and a bounded child. A projection's `field` is a zero-based index.
- `requiredLive` gives the required occupancy on each ordinary exit. Null
  means no fixed occupancy. `declaredOrigin` applies even to a vacant output.
  In `typePermissions`, null means unavailable, an empty list means the type
  supports the operation, and names are type parameters that must support it.
  A live loan can still prevent an operation on its parent.
- `heldGrants` reports the protocol state. It is null on synthetic dispatch
  steps without a separate grant state. `obligations` lists requirements at
  the operation. `unwindOnFault` excludes actuals transferred to the callee.
- In `call`, `procedure` and `types` identify the checked target. If an
  exact binding selects another worker, its name and labels appear here,
  including in a typed-hole suggestion. When `procedure` still names a
  method, `implementation` gives the selected worker's `procedure` and
  forwarded `types`. It is null if the binding is unresolved or an exact
  override could still take precedence. Each binding maps the checked
  target's public `formal` label to the caller's physical `actual` slot,
  with its exit occupancy and origin. A taken scalar omitted from the
  logical results is vacant on that exit, including a numeric type
  parameter such as `T:float`.
  An anonymous result has an empty `formal` label. To look up the destination,
  match `actual` to a slot's `name`. If the caller returns it anonymously too,
  the slot's `sourceName` is empty. A failed window preflight keeps the input frame.
- In each binding, `scalarReadOnly` is `true` when Core verifies that
  the selected worker and its callees preserve this
  [scalar input](../spec/SPEC.md#literal-and-repeated-scalar-arguments).
  In the [bank example](../tests/integration/linked_calls/banks.vive),
  `save_word` reads `value` and needs `edit mark` because `remember`
  pushes a word onto that bank. It can then pass `mark` twice to
  `erase`. Both parameters are `val` copies, so `cleanup` keeps the
  caller's word and its saved stack.
  An open argument can still fix the worker. For example, two uses of
  the same type parameter exclude an override that needs different types
  at those positions. Check the call's `types` when comparing permissions.
  A helper can forward a scalar to a method that promises `read x:T`
  even when the receiver is still open. Each implementation must honor
  the promise.
  A write followed by restoration fails this check. `false` means Core
  could not verify preservation. `null` means the place is vacant or its
  type at this call is not a concrete scalar. A logical call still needs
  any declared `edit` argument marker. In a [typed-hole suggestion](../tests/integration/tooling/holes.py),
  `actual` names the available place. A result call to an editable physical
  slot can pass a copy of the scalar. In the admitted caller's report,
  `actual` then names the copy.
- `mayFault`, `workerSafe` and
  `isolated` include callees. Null means the effect depends on a type or
  implementation still to be selected. `byteBankWrites` lists zero-based
  span and view formals requiring separate saved-word stacks. For an open declaration the
  list includes potential writes by implementations the caller could select.
  A `sharedBank` obligation names the target, type arguments and zero-based
  `position` whose stack the selected implementation must leave untouched.

Each `--try` replaces the whole authored line in memory, preserves indentation,
and checks the captured program independently. `trials` lists admitted calls
or the first compiler diagnostic for each proposal. For an admitted edit,
`sameBody` compares the selected procedure’s storage contract, lowered
instructions, call and task requirements and both exits.
In [`std.crc32`](../std/crc32.vive), changing
`crc32_ieee_update_portable(..)` to
`crc32_ieee_update_portable(src, edit crc)` keeps the same body
and the same imported worker. If the
comparison fails, `difference` explains what changed. For example,
in [an arm of a match](../tests/integration/source_forms/match_calls.vive),
changing `1 => tick(edit count)` to `1 => return tick(edit count)`
replaces a jump with a return. Both calls typecheck. Removing an
isolation requirement changes the contract even if the executable
instructions stay the same. A local rename can also change the comparison. For edits to shared source, [compare the whole package](../../surface/EDITING.md#try-shorter-spellings-in-a-package).

A line can also express
a primitive without a call. Trials leave disk unchanged and do not execute
code. The [language server](../../editors/vive/README.md) also accepts trials
against unsaved sources and a project's selected implementations.

Add `--shorten` to look for a shorter spelling in a function body.
For an inline body, the edit starts after `=>`. The edit uses scalar
columns on the full source line, including comments. A call after a
multiline comment closes can still be shortened.
In a logical function, `choose(mode, bits)` can become
`choose(..)` if those are the names of the required inputs in that order.
Omitted optional inputs still use their declared defaults, even if the
caller has places with the same names.
Consecutive fields from one record, such as `row.mode, row.bits`,
can become `..row`. Operands from other sources stay outside the range.
For qualified inputs, the inspector shows the published path in each
slot's `sourceName`. A `val` input and its private copy share this label.
Their physical slot names differ. Given `fn width(..bounds:Ends)`, it can shorten
`width(row.bounds.low, row.bounds.high)` to `width(..row)`.
In a physical call it can shorten `invoke width(3, 3, result: end)?`
to `invoke width(..3, result: end)?`, keeping the named destination.
The tool reads the call with the Surface argument parser. It considers
adjacent names, fields widened with a conversion and repeated scalar
literals. In the [method example](../tests/integration/tooling/forward.vive),
`dst.set(src[i], 11, 11)` becomes `dst.set(src[i], ..11)`.
The indexed read stays in place. Each `11` gets its own input type.
A record field that would shadow a different input rules out the edit.
Explicit edits, transfers and borrows remain in place.
[Try it with the installed compiler](../../python/README.md#look-up-a-call).

An assignment such as `first second := src.first, src.second` can
become `first second := ..src`. In either exit, the tool can also
suggest a repeated literal. For example, `return 7, 7, 9` becomes
`return ..7, 9`. This still initializes all three results.

For an integer conversion such as `size = word(row.count)`, the query
can suggest `size = row.count`. A declared `size:word` preserves the
widening. If `size` would instead inherit the field's narrower type,
later arithmetic could overflow earlier. The tool leaves that cast alone.
When a declared destination is named `count`, it can suggest
`count = ..row` to preserve the wider type.

For `count:word := row.count`, the tool tries `count := row.count`.
It keeps the annotation if inference would narrow `count`.

A numeric update such as `count = count + step` can become `count += step`.
Adding or subtracting one can become `count++` or `count--`.
The edit keeps any enclosing loop or branch. For example,
`if active then count = count + 1` becomes `if active then count++`.
An explicit wrapping addition keeps `+%=`. The tool leaves
`count = count * 31 + step` alone because `count *= 31 + step` would
add before multiplying.

When the replacement passes admission and preserves the caller’s checked
frame and instructions, `shorter` gives the replacement `text`, its span in
`source` and the full `trial`. The offsets `start` and `stop` count Unicode
characters from zero and exclude `stop`. Ambiguous or unsupported lines
have no `shorter` field. In a project, the server can reuse the checked
program if an edited indented body lowers to exactly the same declarations
in the saved file scope. An inline edit also rechecks the header containing
its expression. Nothing is written to disk.

Use [`vive package inspect --edits`](../../surface/EDITING.md#try-shorter-spellings-in-a-package)
to try several replacements together in a source package. It reports
whether the selected edits preserve the checked program.

## Check proof coverage

Use `./dev coverage` to build and run the selected reader. The ordinary Core
compiler handles `FILE --typing` and `FILE PROCEDURE --waits` on its own.
The [installed compiler](../../python/README.md#compare-native-and-reference-results)
supports both queries with `vive coverage`.
Projects, explicit providers, host metadata and full reports use `viveCoverage`.
If you call `core/.lake/build/bin/vive coverage` directly for those queries,
build both tools with `./dev build vive viveCoverage` after changing the compiler.

With just the proof reader built, `./vive coverage FILE NAME` runs it directly.
For a project, pass its directory, manifest or archive. Repeat `--feature NAME`
to select features when resolving its sources and dependencies.

With a file path alone, `coverage` reports each public worker once, including those explicitly re-exported. For `pub import "reader.vive" (read as next)`, query `next` with `coverage` or `inspect`. The report keeps the worker’s defining name and location. A named query can also select a private helper defined in the requested file.

For an `edit` parameter of type `mutslice<T>`, query the procedure by its
source name or published alias to inspect its bounded worker. This worker
stays private to the checked program and has no native export.

For a helper instantiated from a family, both `coverage` and `inspect`
accept its unique local source name. For example, query the copy of
`deque_wrap` in `owned_deque.vive` with
`./dev coverage core/std/owned_deque.vive deque_wrap`. If several
instances match, select the exact `procedure` listed in the diagnostic.
For a Surface import, use the defining module as the entry to query
one of its helpers by its unqualified source name.

From the repository root, query one named [deque operation](../std/owned_deque.vive).

```sh
./dev coverage core/std/owned_deque.vive deque_front
```

Open `exports[0]`. Its `graph` is `declaration` because `deque_front<T>`
is generic. The `bodies` array lists `deque_front`, `deque_get` and an
instance of the private helper `deque_wrap`. The helper’s generated
suffix starts with `@` and can differ between queries.

`checked` lists ordinary compiler checks. In `proofs`, `typing.status`
and `sourceContract.status` are `proved` with the element type `T`
left symbolic. `dequeRead.status` is also `proved`. It identifies the element
returned by a successful read and its refusal conditions under the stated
ring assumptions. `scheduler.status` is `unsupported` because the
projected scheduler has no slot for `ref<Deque<T>>`.
The direct read proof accepts either operand order when adding the
head and index. The symbolic library reader also recognizes both
orders for word addition, multiplication and bitwise AND, OR and
XOR. It applies the corresponding unsigned 64-bit commutativity
law to operands it has already read. The instruction order, refusal
conditions and other proof obligations remain unchanged.

The same reader uses these word facts for full-width unsigned domains.
For example, a nominal word total can refuse during a checked scalar
addition. The reader proves when the sum fits and that refusal leaves
the destination unchanged. It also handles unsigned comparisons,
bitwise AND and OR, bounded shifts by a constant, Boolean tests and
casts to an unsigned interval starting at zero. Signed 64-bit comparisons
use the original bits for equality and flip the sign bit on both operands
for ordering. When both words are known, the reader evaluates the
selected integer operation at its declared width and range.

An entry can have different verdicts for [source meaning](#what-does-the-source-mean),
[execution](#what-survives-execution), [emitted C](#which-parts-of-the-emitted-c-does-the-reader-check)
and [native optimization](#what-does-the-native-plan-preserve).

Query the entry that uses a [deque](../std/owned-collections.md#check-a-deque-caller),
[vector](../std/owned-vector.md#check-an-imported-vector-operation) or
[slice](../bench/slices/README.md#check-a-slice-caller).
Its `librarySemantics` proof checks the selected operation and how the
caller returns its result. A direct `&xs[i]` or `xs[i]` on a shared
vector or slice can have this proof without a named library call.
For a tagged vector reply, the first claim describes the caller's
returned slots. The remaining claims describe the modeled operation.
In [`offer_pair`](../tests/integration/tooling/vector.vive), for example,
the caller keeps its input and returns two words even when the modeled
push consumes the offered copy. The proof includes the final memory.

You can also select the library declaration itself. Try
`./vive coverage core/std/vector.vive iter`,
`./vive coverage core/std/deque.vive pop_front`,
`./vive coverage core/std/map.vive iter_len` or
`./vive coverage core/std/btree.vive btree_release_empty`. The name and declared
type parameters suggest an operation. For example, `map_iter_len`
counts the unvisited residents. The reader must prove the
result on the selected body. When `graph` is `declaration`, this
proof covers the unspecialized Reference body under the reported
assumptions. Query a concrete caller to check its selected instances.
For `./vive coverage core/std/deque.vive append` and `split_off`,
the reader checks how the declaration passes its resident type to
the allocation and transfer workers.
The workers can take different type arguments. In
`./vive coverage core/std/vector.vive push_slice`, the copy worker
uses `T` and the push worker receives the resulting `buffer<T>`.

Try `./vive coverage core/std/btree.vive btree_init` to check construction.
The tree reserves at least four entries and requests its node arena,
links and entries in that order. The proof gives the owner on success.
On refusal it gives the unchanged input slots and the release of any
granted storage in reverse order. The same
[allocation reader](../Vive/Core/Reference/Library/Collection/Methods/Allocation.lean)
checks the constructors of tree sets, linked lists, heaps, byte vectors,
UTF-8 strings and fixed-width row vectors. A list, heap or tree caller
can put the capacity before the result, as in
`pub fn values(n:word) -> xs:LinkedList<word> => list_init(n)`.

For a [linked list](../std/linked-list.md), try
`./vive coverage core/std/linked_list.vive list_iter_mut_next_back`.
On success the visit holds a vacant node at the yielded item's handle.
On exhaustion the caller recovers the iterator intact.

In a generic caller, the checked call supplies its own type arguments.
Try `./vive coverage core/tests/integration/tooling/vector.vive generic_last`.
It refuses an empty vector and otherwise returns the last resident.
The caller `skips_one` also refuses a one-element vector, so it has
no proof of `vector.pop`.

For [integers](../Vive/Core/Reference/Library/Order/Model.lean)
this reader can prove a minimum, maximum, equality, strict comparison or closed
interval test. The report gives the input width and signedness and any
range the worker itself enforces. In
[`between`](../../surface/spec/examples/value-record.vive), the three
inputs are octets. The reader follows the bounds through the copied
record and proves the interval is empty if the lower bound exceeds the
upper one. The C parameters of `between` have type `uint8_t`, so they
carry only values from 0 to 255. For a declared range smaller than
its C type allows, as in
[`run_min`](../../surface/tests/stdlib/order/client.vive), inspect
`renderedExport` for the guard that rejects inputs before the worker runs.

For an ordinary generic with a refusal-free default, `bodies` also
includes its exact overrides. Checking their exits tells the reader
whether a caller always receives a result. For example, `map_reserve`
uses a different bucket placement for word keys. Both placements
return a position on every path.

An open `policy fn` can have a binding that refuses even when its
default always succeeds. Admission and `sourceProgram` keep a local
loan live across the call if the refusal branch still needs it.

**Exit 0 means the query ran.** Read each result you rely on. Full reports
include `theorems`, `claims` and the applicable `assumptions`. On
`unsupported`, `firstUnsupported` gives the reason and, when available,
the procedure, source location, PC and instruction.

When `renderedViews` or `grantedViews` checks the two optimization
profiles separately, read `profiles.speed` and
`profiles.sizeOrUnoptimized` even if both are unsupported. After C
preprocessor selection, each profile can get past the worker named
by the overall `firstUnsupported` and stop at a different one.
If `firstUnsupported.reason` starts with a procedure name, match it
to `bodies[].procedure` to find the source instance and location.

| `status` | Meaning |
| --- | --- |
| `proved` | The listed theorem applies under the input assumptions. |
| `conditional` | Additional obligations apply, such as a provider returning a declared payload. |
| `refuted` | A checked witness contradicts the named claim in its stated model. A call-policy witness lists the feasible call PCs and callbacks leading to the violating worker. |
| `unsupported` | The reader reached a boundary it could not justify. |
| `checked` | The projected progress check found no blocking waits and supplies an empty theorem list. |
| `no bodies` | A declaration typing query had no procedure body to check. |

For a checked index, try [`slot_value`](../tests/integration/integers/kernels.vive).
Its index `i` is a byte. At 255, `row[i + 1]` refuses and
`row[i +% 1]` selects element zero. The array has room for element 256.
`sourceEvaluation` checks that the arithmetic still uses the byte type
before the result widens to a word.

### Choose the graph

```sh
./dev coverage examples/durable-kv/service --entries
./dev coverage examples/durable-kv/service service.main
./dev coverage examples/durable-kv/service server.vive::workers --waits
./dev coverage core/std/tasks.vive --typing
./dev coverage core/std --recursive --typing --report /tmp/vive-types.jsonl
./dev coverage core/std/tests/sync/results.vive outcomes --waits
```

| Query | Scope |
| --- | --- |
| `FILE` | Full reports for workers the entry file publishes, including re-exports. |
| `PROJECT` or `--entries` | Compact inventory of locally defined concrete bodies, including private helpers. Use a named query to expand a row. |
| `FILE PROCEDURE` or `PROJECT MEMBER` | One entry with its selected bodies, including imported workers. In a project, use the inventory's `procedure` or `sourceName`, a unique short name, or `path.vive::name` relative to the root manifest. Ambiguous names list the available choices. |
| `--typing` | One typing decision for the linked declarations, including open generics. Read `typing.status`. |
| `DIRECTORY --recursive` | Tracked `.vive` files as independent inputs. With `--typing`, one declaration decision per file. `--report PATH` saves one JSON line per file including failures. Query projects separately when a file needs package context. |
| `FILE PROCEDURE --waits` or `PROJECT MEMBER --waits` | Interaction progress for the named concrete entry. |
| `FILE PROCEDURE --without PASS` | Check the selected public C export. Repeat `--without PASS` to disable more passes. The report lists the symbol, disabled passes and applicable `renderedExport`, `renderedViews`, `renderedHost`, `grantedExport` and `grantedViews` claims. |

If the reader cannot validate an optimized loop, try its scalar body.
Use the same options for coverage and C emission.

```sh
file=core/tests/integration/typed_lanes/maps.vive
./dev coverage "$file" payload_width --without loop-lowering
core/.lake/build/bin/nativeC export "$file" payload_width vive_entry --without loop-lowering
```

The report names the export in `symbol` and the disabled passes in
`without`. In `exports[0].proofs`, both `renderedViews` and
`renderedExport` are `proved` for this request. Omit
`--without loop-lowering` to check the default export and read
the source and graph claims.

For [`row_cells`](../tests/integration/ambient_f32/rows.vive),
`--without loop-lowering` selects the scalar worker.
`renderedViews` remains `unsupported` because the ambient operations
need permission. `grantedViews` is `conditional` for this worker.
To emit it, keep the same pass settings and use
`--trust-foreign-module core/std/ambient_f32.vive`.

For `view<u8>` and `mutview<u8>`, the public wrapper checks a byte
range. In the [typed octet example](../tests/integration/source_forms/logical_calls/windows.py),
`renderedViews` covers whole and bounded calls to raw workers and
the inlined byte load and store. It also checks equality, cuts and
packed reads and writes directly on typed octets. Native element
access through `view<T>` uses `renderedExport`.
The [prefix sum](../tests/integration/compatibility/1.0/prefix_sum.vive)
has `renderedWorker`, `renderedExport` and `renderedViews` proofs. Its
typed octet cut is a byte window. The [worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Plain.lean)
checks it as a window with one-byte elements. There are no object
instructions to report under `renderedObjects`.

The [descending byte cursors](../tests/integration/object_views/proofs.py)
read a field, write through another cursor, then read a wider field
at the first address. The speed profile can cache `p *% 2` or
`48 -% p *% 2`. In the second case, moving `p` back one moves the
address forward two bytes. The [iteration proof](../../proofs/lean/ViveProofs/Renderer/Views/Iteration/Words.lean)
relates its unsigned C increment to the signed change per lap, modulo
2⁶⁴. A displacement such as `+% 0xfffffffffffffffe` moves back two
bytes. For subtraction the reader negates the literal modulo 2⁶⁴
before interpreting the change. Word comparisons remain unsigned.

The same loop can read `data.u16be[at]` at byte offset `2*at`, then
read `data.u32le[@at]` at byte offset `at`. The element index retains
its overflow check. The [address proof](../../proofs/lean/ViveProofs/Renderer/Views/Ordinal/Access.lean)
compares coefficients, offsets and strides modulo 2⁶⁴. The guard
bounds the mathematical position of each window and its subfields.
A [cached word](../../proofs/lean/ViveProofs/Renderer/Motion/Affine.lean)
can supply a later index through an exact copy. The reader stops
propagating that copy at a write to either cell, a join or a new lap.

An invariant index such as `first *% 0x8000000000000001` can be
cached before the first lap. A second initializer can read that word
to compute the byte offset of `data.u16be[at]`. The
[preheader proof](../../proofs/lean/ViveProofs/Renderer/Views/Iteration/Opening.lean)
follows declaration order. It checks the original operands and carries
each affine word's value at initialization into later declarations.
A word's per-lap increment takes effect only after the lap.

The [borrowed word](../tests/integration/checked_optimizer/accesses.vive)
in `borrowed_call` keeps its C pointer width and target in the
[view proof](../../proofs/lean/checks/ViewServices.lean). For a
by-value export the private C type includes the export symbol.
The reader checks the declaration using that complete name.

A byte export can also satisfy the object model. For example,
[run](../tests/integration/source_forms/byte_effects.vive) has an
object proof in `renderedExport`. Its full report keeps the byte
proof under `renderedViews.linked`, with its own assumptions about
the active runtime header and the caller's byte order. If only the
byte proof applies, it appears in `renderedExport`.

The [local loan examples](../tests/integration/source_forms/logical_calls/scalars.py)
select a scalar with `r := if p then &a else &b` or select one of
two fields in a `repr C` record. The object reader checks both addresses
and the read through the chosen pointer. Reading `.bits` sign-extends
a signed integer to a word. For `f32` and `f64` it preserves the IEEE
encoding, including the sign of zero and the NaN payload.

When a worker passes the same scalar twice, a C pointer parameter
can receive the address of a temporary. The object reader checks
that the source, temporary and parameter use the same scalar type.
A write to the temporary leaves the source unchanged.

In [reopen](../tests/integration/object_views/proofs.py), a worker
borrows two local arrays. It reads the first slice and edits its array
while the second slice is still live. A third call reopens the edited
array. The object reader checks which pointers the callee needs at entry
and which it returns on each exit. To separate the two loans, it checks
each pointer’s possible backing slots at creation, across calls and
along control-flow edges.

A worker can read a borrowed input or return an address into it.
In the field example, `pick` selects the address and `relay` passes
it back. The model adjusts the address's frame depth at each call and
return. For pointer results, the callee must retain every pointer and
protect only pointer slots. The [return proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Restore.lean)
then finds the same owner among the suspended caller's protected slots.
A callee that also borrows its own local storage can fall outside this
profile.

These examples have `renderedWorker` and `renderedExport` proofs.
An address names a slot in the current frame or a suspended caller.
The reader models the slot's value as inline bytes or a normalized
scalar at its declared width. The reader first checks the entire worker
group with every pointer protected. For these certificates,
[`referent`](../../proofs/lean/ViveProofs/Renderer/Objects/Compiled.lean)
proves that the slot still contains the original value at every step
where the pointer is present. Its `allPointers` premise also applies
when a speed profile selects the C labels.

In [`pair_rows`](../tests/integration/object_views/proofs.py), the caller
passes one row window to two read-only parameters. Both rendered claims
cover this call. The reader checks that the callee retains both descriptors.
[`routed` and `keepsDescriptor`](../Vive/C/Objects/Group/Parameters.lean)
show that no writable argument names their caller cell and that this
cell keeps its value on either return. The worker still assumes distinct
entry slots and valid C `restrict` pointers.

In [`reload` and `reread`](../tests/integration/object_views/proofs.py),
a loan ends, its owner is updated, and a fresh loan reads the new value.
In `reread_slice`, the slice stays live across both calls. Its descriptor
points into the caller's allocation while the worker updates its local
copy of the selected word. An inactive C pointer can still hold the old
snapshot. If the full check fails, the reader can use checked occupancy
to propose which pointers need protection at each block. It checks every
pointer access and call argument. Each transition must preserve the
needed owners and carry each needed pointer forward or assign it afresh.
A call can reuse a slot after a loan ends. In the
[floating-point example](../tests/integration/source_forms/logical_calls/scalars.py),
`second(x, hold(&x))` reads the second input through a reference.
The worker can then pass the original `x` slot as the first input.
These reports cite [`Group.Current.referent`](../../proofs/lean/ViveProofs/Renderer/Objects/Group/States.lean)
for the protected pointers. Worker execution and return proofs still
cover the whole group. The proposal changes no generated instructions.

[`order_rows`](../tests/integration/object_views/access.vive) sorts by
page and line. The [ordering proof](../../proofs/lean/ViveProofs/Libraries/IndexedSort.lean)
checks the declared keys and the insertion budget. Each row read also
validates the timestamp. The
`renderedWorker` and `renderedExport` proofs cover
exchanges already made when a later row fails that check.
The same two proofs for [`byte_layout_axes`](../std/strided_layout.vive)
include the dimension checks and the sort of the retained axes.
[`byte_layout_envelope`](../std/strided_range.vive) walks the shape
and strides together. Its worker and export proofs check both reads
against the shared element count.

For byte inputs, the object reader also checks plain C workers and
public wrappers with bounded scalar values. In
[`partial`](../../surface/tests/control-flow/direct-conditions/typed.vive),
a loop can edit several bytes before its bounded counter overflows.
`renderedWorker` and `renderedExport` cover those edits on refusal even
though `renderedViews` cannot read this worker. The view reader keeps its
own verdict, including for byte loops with separate speed profiles.
In [`peak_quotient`](../bench/optimizer/word-narrow/accumulators.vive),
the fast loop needs private counters, and the final division has no C
variable for its remainder. If the C frame ends early, the reader checks
that every remaining Core declaration is a word. The
[storage proof](../../proofs/lean/ViveProofs/Renderer/Views/Group/States.lean)
places all parameters, named words and live non-word values before
the counters.

The [little-endian bit packer](../std/bit_packer.vive) edits a byte span
and keeps its position and pending bits in a resource. Run
`./vive coverage core/std/bit_packer.vive bits_le_finish` to see the
worker proof. For a struct of words without a `repr C` layout, the
reader checks the emitted typedef, each named member and the order of
assignments. It follows complete transfers and individual reads without
assuming byte offsets. The proof covers the destination bytes and the
writer returned on refusal. In-place member edits and public wrappers
that pass a resource require separate evidence.

Run `./vive coverage core/examples/collect_once.vive collect` to see
an immutable reference passed beside a slice and a writable bitmap.
[`collect`](../examples/collect_once.vive) reads both fields of
`wanted:&Key` and marks each matching job once. The worker proof
assigns each immutable input its own allocation at offset zero.
The public proof checks the alignment and extent of the single key,
the slice and bitmap lengths, and separation from all writers.
A refused worker can leave earlier bitmap edits visible. The wrapper
publishes the total only on success.

For an immutable input slice in its own protected allocation, the object
reader checks that the C descriptor length is the logical element count.
This covers the [word-byte window](../std/word_byte_window.vive) constructor
and the worker and public wrapper for
[`offset_progression`](../std/strided_range.vive).

In [`read_word`](../tests/integration/tooling/slices.vive), the guard
`i < xs.len` lets C omit a second bounds check at `xs[i]`. A prior
successful borrow can serve the same purpose. The reader verifies that
the earlier result still applies to this slice and index at the borrow.
A checked subrange has its own count, including zero for the null
descriptor of an empty interval. Returning a subrange to the caller
requires evidence of its backing allocation and offset.

In [`picked`](../tests/integration/object_views/proofs.py), a comparison
with `xs[i]` chooses 7 or 15. C uses a bit mask to select the value.
The parser consumes the unlabelled assignments after the jump. The
proof checks the comparison, mask, destination and jump. A caller of
`picked` can get the same worker and wrapper proofs.

Run `./vive coverage core/std/word_byte_window.vive word_byte_window_words`
to see how the protected-input reader checks a returned interval. It
follows the window's two declared word fields, the choice of leading
byte count and the call to `vv_slice_open`. The worker returns the
leading byte count, the interval of complete words and the remaining
byte count. The input bytes must stay protected from writers. The
worker proof covers the interval at its actual address. The same
reader follows the input count when a worker splits a slice or returns
an end element with the remaining interval. An empty returned interval
uses a null descriptor. A public wrapper carrying the opaque window
needs a separate argument proof. A scalar caller that constructs the
window locally can get both worker and public wrapper proofs, as in
[`count_words`](../tests/integration/object_views/proofs.py).

A caller of [`slice_split_last`](../std/slice.vive) receives an element
pointer and the remaining slice. The reader resolves each result's
declared lender to the caller's argument slot, then checks the call,
its result destinations and every later read. This lets a scalar
consumer carry the interval proof across the call. A worker returning
`&xs[i]` directly uses the same protected interval and can rely on
an earlier check of `i < xs.len`.

For a [tested packed call](../tests/integration/source_forms/logical_calls/packed.py)
such as `if try invoke first(data.Samples[i..], x)`, `sourceFramed`
follows the full byte view and the cut in sample units. When the bytes
come from a record field, it also checks the field and its full extent.
You can pass an [opened scalar field](../tests/integration/source_forms/logical_calls/windows.py)
from a borrowed record alongside the window. For `layout(..):&Layout`, a read of `limit` in
`if try invoke fits(src[1..], limit)` is checked as a read of `layout.limit`.

A whole-input call can renew immutable field loans before the next
[window choice](../tests/integration/source_forms/logical_calls/windows.py).
Control flow enters that setup at the call’s continuation. The source
reader locates arithmetic, comparisons, membership tests, field reads
and count loop increments after the generated loans. It checks that
the word operands of arithmetic and comparisons survive the setup.

A fixed argument can turn comparisons in a called worker into jumps.
For `renderedViews`, a jump replacing a reachable comparison must
take the same branch. When the worker's own bounds leave the branch
open, the interval proof accounts for every call from the requested
entry. If none can reach the comparison, the jump may name either
original successor. The [worker check](../../proofs/lean/checks/ViewC.lean)
uses the same loop with a fixed mode and a variable mode.
A fixed comparison can leave a call without a C label. The selected
graph needs [concrete procedure headers](../Vive/Core/Native/ViewC/Group/Image.lean).
[Source typing](../Vive/Core/Reference/Typing/Code.lean) then resolves
the calls, including those on the eliminated path. The reader still
checks each retained label and its target. The example that selects
binary32 or binary64 addition rejects a redirected call.

A byte worker can use fixed-width casts such as `u8.from_bits`,
`word(u32.max)` and a checked conversion from a signed integer to
`word`. The model keeps the low bits of a signed cast and interprets
them in two’s complement. The native C implementation must agree.
The reader also checks the bounds, temporary, destination and refusal
edge of a conversion to a word-sized interval. Refusal keeps earlier
byte edits and leaves the result untouched. The
[worker check](../../proofs/lean/checks/ViewC.lean)
exercises these operations together in a byte store.

When the speed worker skips a run of bytes with fixed bits, the
[C reader](../Vive/C/Views/Seeking/Syntax.lean) checks the masked
comparison, the size and offset of each word copy and both jumps
back into the scalar loop. The
[group proof](../../proofs/lean/ViveProofs/Renderer/Views/Seeking/Masked.lean)
shows that the scan finds the same prefix in either byte order.
It assumes `memcpy` copies the specified bytes into each 64-bit
word. On a mismatch the worker resumes just after loading the
first rejected byte. At the bound it resumes the original loop
test, including any failing load that follows.

Private byte workers can pass records and variants with unsigned
64-bit integers, Booleans and nested records or variants. The reader
checks C type declarations, field order and any empty destructor.
A direct assignment between objects of the same nominal type preserves
the active payload. Reading `.tag` returns its discriminant. For
both legal C Boolean values, [copying a flag](../../proofs/lean/ViveProofs/Renderer/Views/Group/Payloads.lean)
agrees with assignment conversion. When a worker omits a tag test,
the proof must establish the active arm from earlier steps. Lean readers
of `Vive.C.Views.Compound` handle `.copy dst src next` for an object
or a variant’s `.tag` field. For example, the
[variable-length integer reader](../../surface/tests/algorithms/storage-uvarint/source.vive)
returns the width and value of the `Found` arm. The public byte entry
keeps its ordinary signature.

The speed profile of `./dev coverage std.json json_quoted_len` uses
two 32-bit predicate counts. The [replay proof](../../proofs/lean/ViveProofs/Renderer/Views/Lanes/Paired.lean)
checks the scalar path selected by each possible byte. It bounds
each partial count by the batch size and matches both totals, the
retained byte and flags, the cursor and the number of steps on the
selected paths. `json_quote` calls the same loop before writing.

With a word operand, `value.bits & word(i32.max)` uses the same
mask as `value.bits & i32.max.bits`. A nonnegative integer endpoint
fits the word. A negative endpoint still needs the ordinary conversion.
The [view example](../../proofs/lean/checks/ViewC.lean) checks the emitted
mask and rejects one that retains the sign bit.

An ordered byte loop can compute its stop in a local word. The
[preheader reader](../Vive/C/Views/Preheader/Parser.lean) reads the
count and capacity tests together. If the guard tests only capacity,
the reader obtains the start and stop from the comparison in the
guarded loop. [`direct_choose`](../../proofs/lean/ViveProofs/Renderer/Views/Preheader/Count.lean)
shows that computing their distance preserves the branch chosen by
the emitted tests. On the guarded path,
[the proof](../../proofs/lean/ViveProofs/Renderer/Views/Ordinal/Activation.lean)
uses the cursor, stop and view extent at that point in the worker.
The count may use a constant if the guard proves it equals the
invariant stop word read by the loop body, as in
[`paint_put`](../../surface/tests/libraries/byte-module-dag/sibling.vive).
The [checksum example](../../proofs/lean/checks/ViewC.lean) rejects
an extra byte of capacity or the wrong view in the emitted guard.
A fitted loop uses the same entry test and checks each cursor's
first position, width and stride with `vv_rt_loop_span`.

In a typed copy loop, `i < n` leaves room to increase a word cursor
by one. The [comparison proof](../Vive/Core/Difference/Comparison.lean)
checks that the gap still holds at the increment. The
[loop example](../../proofs/lean/checks/ViewC.lean) verifies the resulting
unconditional C edge and rejects removing the overflow check for `i += 2`.

For host slices, `renderedHost` can check a loop selected by their
capacity tests alone. Both copies must compare the same cursor with
the checked stop, which can be a word slot or a literal. In the [record lookup](../../proofs/lean/checks/MappedC.lean),
a cursor already past the stop reads no record, even if the capacity
test selects the loop without bounds checks.

A post-test loop reads its first record before comparing the advanced
cursor with the stop. For an increasing unit step, the fast path
requires a positive distance to the stop and checks that each guarded
slice covers the interval. The [proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Ordered/Pretest.lean)
covers the first operation on either path. In the [two-slice scan](../../proofs/lean/checks/MappedC.lean),
a cursor already past the stop still attempts one lap. A short slice
can refuse on that lap or on a later one.

For a fixed positive or negative stride, a record walk can use the
runtime count and span helpers instead. The first comparison can
precede the first read or follow the first advance. The [cursor proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Ordered/Traversal.lean)
matches the direction, stride and comparison against the C backedge.
An equality test can continue on its false branch. If a stride skips
the target of that test, the helper declines the fast path. The
[linked host profile](../../proofs/lean/ViveProofs/ABI/Mapped/Host/Runtime.lean)
reads both helpers from the supplied runtime header.

For a standard module, use its import name. From the checkout root,
`./dev coverage std.search lower_bound` checks the lower bound search.
If a standalone client uses `import proc adjust`, pass `--core-library
PROVIDER` to select the file that publishes `adjust`. This works with
a named entry, `--entries` and `--typing`. For package dependencies,
query the [project](packages.md).

In the [search client](../tests/integration/tooling/intervals.vive),
`window` returns a tagged pair of domain indexes from `input[first..last]`.
Its `windowed bounds` claim requires sorted words only inside that window.
Both indexes are relative to `first`. They delimit all matches or coincide
at the insertion index. An empty window yields two zeros. Invalid endpoints
refuse before any call or element access. The `swapped` entry uses the
endpoints in reverse order and gets no such claim.

To check a generic library operation at a concrete type, save this
client as `/tmp/iter_probe.vive`. It reads the iterator's length while
the borrow from `deq` is live.

<!-- vive:check -->
```vive
import std.deque
pub fn iter(deq:&deque.Deque<word>):word
  using it := deque.iter(deq)
  return deque.iter_len(deq, it)
```

```sh
./dev coverage /tmp/iter_probe.vive iter
```

Read `exports[0].bodies` for `iter` and the two deque operations
specialized at `word`. Under `proofs`, `sourceProgram`, `sourceFramed`
and `sourceOwnership` each report `proved`. The `deque.len` claim under
`librarySemantics` states that, for a valid word deque, the result is the
number of live elements and the view and memory are unchanged.

In the [collection client](../tests/integration/tooling/wrapped.vive),
`window` selects a range and observes its length. The certificate checks
the published window at the match arm and its absence on refusal.
`index_of` reads a vector through a shared record, and `quote` reads a
word map through a retained record. For each admitted entry, the report
describes the returned tags and payloads. A client that substitutes a
different key, discards the price or reverses the append gets no such claim.

Append `--host-types METADATA` to a file query to bind native layout facts
for an opaque owner at its declaring module. Each line uses the `nativeOwn`
format with the declaration name, absolute module path, Rust type, byte
size, alignment and destructor symbol. The destructor is trusted.

### What does the source mean?

| Query field | Question answered |
| --- | --- |
| `typing` | Do the recorded occupancy, loans, permissions, obligations and grants agree with an independent, terminating [Core type checker](explicit-typing.md)? |
| `sourceContract` | Does the retained signature agree with the checked types and exits? In a standalone file it traces [inherited `deadlock_free` promises](../tests/integration/callable/promises.vive) through `impl` and `bind`. A re-export such as [`set_insert`](../std/hash_set.vive) uses the linked procedure’s inferred types for vacant frame slots. A framed signature interprets grants such as `@tx` using the [protocol imports preceding its header](../../proofs/lean/ViveProofs/Parser/Layout/Retained/Capture.lean), including grouped declarations such as `import std.channel, std.publication`. |
| `sourceEvaluation`, `sourceOwnership` | Does this entry preserve expression order and checked arithmetic? Who owns the outputs on each return? |
| `sourceFramed` | Does the [framed reader](../Vive/Compiler/Correspondence/Framed/Storage.lean) recover the operations of the selected procedure and its helpers from their lexical bodies? For an [indexed read](../Vive/Compiler/Correspondence/Framed/Indexed/Recording.lean) it follows each loan or snapshot. For a packed write it checks the editor, including which row, window, layout and value it uses, and the arguments retained on both exits. |
| `sourceTables` | Does each selected literal table have the width and elements decoded from its declaration? A lookup returns the element at a valid index and refuses with the original index outside the table. The report counts table workers and words. [Lookup theorem](../../proofs/lean/ViveProofs/Tables.lean) |
| `sourceTraversal` | Does each recorded `for` or `repeat n` visit consecutive positions in order? `repeat n` captures the count once and leaves the index private. The proof identifies direct index, byte and span deliveries. For one whole table row, it also reconstructs the decoded source line. For paired sources and explicit bounds, it covers the cursor and ordered commands. An interruption visits a prefix. A false test exhausts the interval. The report counts sites and their workers. In a typed [scheduled worker tree](../../proofs/lean/ViveProofs/Traversal/Scheduled.lean), the range history applies to each active frame, suspended caller and completed child. [Traversal theorem](../../proofs/lean/ViveProofs/Traversal.lean) |
| `instanceClosure` | Does the inventory include each instance reachable from the concrete root through feasible calls and declared callbacks exactly once? `counts.sourceInstances` counts those instances. `counts.specializedWorkers` includes reachable generated helpers. [Instance selection](../../proofs/lean/ViveProofs/Packages/Instances.lean) |
| `selectedLink` | Do the selected procedures, layouts, library functions and method bindings agree with the admitted instances? |
| `selectedExecution` | Do the linked and prepared graphs agree on completed observations for typed arguments and common initial memory and policy? The report records the scheduler options, both call preflights and their diagnostics. When both preflights succeed, the callable comparison covers return or refusal and public argument slots, or a fault, with final memory. It abstracts instruction counts and fault location text. [Comparison theorem](../../proofs/lean/ViveProofs/Optimization/Selected.lean) · [Paired results](../../benchmarks/results/2026-12-03-proof-census/README.md#paired-results-on-4-december-2026) |
| [`sourceProgram`](../../proofs/lean/ViveProofs/Specification/ProgramReport.lean) | Do the retained definitions and linked Core agree on completed calls, faults, memory and provider state through the whole reachable graph? |
| `sourceSchedule` | For an entry with a worker split or scheduler operation, do the two graphs have the [same worker tree and world](../Vive/Compiler/Correspondence/Scheduling.lean) after each tick? |
| `sourceInterleaving` | Can either graph [replay all worker actions](../Vive/Compiler/Correspondence/Scheduling/Recording.lean) with the other graph’s state after each action, allowing extra ticks for jumps? |
| `sourceTaskObservations` | On an ordinary return, did [each issued ticket](../Vive/Compiler/Correspondence/Framed/TaskDuty.lean) follow a successful dispatcher reply and reach exactly one consumption with its worker's results? |
| `sourceSafety` | Do the [execution guarantees](../Vive/Compiler/Correspondence/Safety.lean) carry over to the authored procedure? |

An explicit Core procedure can have a retained physical signature without
a Surface body. Run `./dev coverage core/examples/dispatch.vive main`.
The reader finds `main` at its declaration site, parses its header, and
infers the buffer’s `owner` type from its use in `alloc`. For a shared
frame, other workers can supply the type of a vacant place.
`sourceContract` proves that the header and checked slots agree on
types, loan origins and which slots are live at entry and each exit.
`sourceOwnership` proves that on success only `result` is live and on
refusal all three slots are vacant. These are physical slot states. A
logical `take` has a separate source transfer plan.

`sourceEvaluation` reads the declaration’s local storage and labelled
instructions. It collects every leading `locals` row, including those
after `tabulate`. Try `./dev coverage core/bench/static-methods/table.vive lookup`.
Each target in an expanded family keeps its own lexical
grant, even if two arms use the same spelling. For `main` the reader
checks both paths through the dispatch against the selected graph. The proof
covers completed serial Reference executions in both directions. It
preserves the ordinary exit and returned slots, or the occurrence of a
fault, plus final memory and provider state. It uses the same selected
callees, policy and provider responses. Step counts and fault details
can differ. Recursive calls enter the interpreted body. Other workers
use the selected definitions.

`sourceProgram.workers.physical` names the workers checked against
retained instructions, byte maps or literal tables. The whole-program
and interleaving proofs use these definitions throughout the graph.
For example, run `./dev coverage core/tests/integration/packages/direct direct_read`.
The caller reaches the imported `wire_read` and `wire_copy<word>`.
The reader finds each declaration before specializing its types and
checking its instructions. If a Lean caller supplies several snapshots
to `reportPackage`, the first image that publishes a linked worker
supplies its declaration, type scope and module. The reader uses that
module to resolve private calls across files in both logical and labelled
bodies. Moving the declaration to a different site invalidates its physical
proof against the old worker, even if a later snapshot contains the old body.

A standalone `Source.Files` value can supply
only `texts`. The reader prepares each file’s lexical scope once and
uses it for both Surface and labelled workers. For instance, an input
of type `Counter` in a `proc` uses the same `type Counter = word` alias
as its `fn` caller. A different callee body can invalidate
`sourceProgram` even if the caller’s own `sourceEvaluation` still holds.

To inspect a saved role signature with a labelled body, run

```sh
./vive emit-core-export core/tests/integration/compatibility/1.0/slots.vive --entry rejoin --export-name rejoin -o /tmp/rejoin.vive
./dev coverage /tmp/rejoin.vive rejoin
```

Both `rejoin` and `split` appear in `workers.physical`. For `= core`
and `= core(name)`, the reader uses the role signature and slot names
elaborated at that site. `sourceContract` checks the logical takes as
well as the physical slots on each exit. A taken input can return in
the same slot. Changing the take to an edit can invalidate the proof
even when both exits leave the same slots live.

Saved procedures retain private role signatures. A caller in the same
file can omit a defaulted input and match either exit of a private helper.
A generated worker whose hidden captures cannot be expressed in a role
signature keeps its full physical header.

A local interface method can have a type parameter absent from every
slot. The saved program imports the original module so the receiver
can still select that argument. Keep the module with the saved file.

Saving a call such as `turn(edit rows[..])` writes a `window.call`
instruction with the offset and count of the mutable child. Regenerate
earlier exports that contain a line starting with `#window` from the
original Surface file. The reader treats that line as a comment and
skips the call.

Run `./dev coverage core/tests/integration/callable/reduce.vive dynamic_fold`
for a variant that delegates two methods. Each private dispatcher stores
a method frame with a binding at the same source site. The reader checks
the generated instructions against the selected worker. It relies on
variant elaboration for the frame and the order of the arms.

`sourceProgram.workers.core` names workers that use the selected Core
definition. A packed worker without retained source has neither a
header nor a body certificate. When using the Lean API, pass `some {}`
as the overlay to `Compiler.Package.admitSources` to keep the lexical
scope needed to substitute declarations throughout the graph.

For a retained entry, `sourceSafety` carries the whole-program proof
through the available Reference execution model. Check `main` above
for serial returns and faults. A literal table has a separate two-step
lookup rule. For a scheduled entry, the report states the assumptions
for each worker’s action order, resource conservation and provider replies.
An entry that has only a checked definition does not receive this claim.

Run `./dev coverage core/spec/examples/storage-nested-split.vive --entries`
to see the workers for `inspect_grandchildren`. The callee and its adapter
share that source name. Select the callee by its `procedure` to see how
the raw header supplies two exclusive child windows. The reader matches
the original file, worker name and slots before expansion. It checks
the expanded frame and replays the labelled instructions through the
same slice expansion. The adapter has its own generated frame.

For a generic local procedure, `sourceContract` checks the signature
and returns in the typed graph with symbolic type parameters. To
check ownership and execution, select a concrete caller.

Two declarations imply a fixed physical signature and an execution rule.

- Run `./dev coverage core/bench/byte-map/reverse.vive alternate`.
  A byte `map` keeps its views and any context live on both exits. Only
  success fills `out`. Here the source selects reverse order, two `u8`
  layouts and the mapper `pair`. `sourceEvaluation` checks completed
  serial executions against the [canonical scalar loop](../Vive/Core/ByteMap.lean)
  for those choices. The loop generator and selected mapper are part of
  the interpretation.
- Run `./dev coverage core/tests/integration/source_forms/table_rows/data.vive values`.
  A literal `table` keeps one word slot live. In two Reference steps a
  valid index becomes its decoded element. An invalid index refuses
  without changing the word. Here index 2 becomes 5 and index 5 refuses.
  Both outcomes preserve memory. `sourceEvaluation` proves this rule
  for the declaration at the worker’s site. `sourceTables` checks the
  width and elements of every selected table against the first image
  that publishes its linked name. If that image replaces the table
  with a procedure, a later snapshot cannot supply the missing table.
  A numeric code column expands to a table with a qualified name. Try
  `./dev coverage core/std/byte_layouts.vive LECells.width`. Its four
  entries are 1, 2, 4 and 8.

A record with `derive zero` generates a procedure that fills a vacant
result on success. Run
`./dev coverage core/std/tests/collections/map_update.vive --entries`
and look for the constructor of `Count`. Its labelled rows initialize
`value` to 7. The reader checks its frame and interprets the generated
rows. The translation from field defaults to those rows is trusted.

The [fixed-source census](../../benchmarks/results/2026-12-03-proof-census/README.md) reports which certificates the compiler constructs for local entries, package members and clients with an explicit Core provider. It gives the first unmet premise for each unsuccessful query.

The [source proof](../Vive/Compiler/Correspondence/Whole.lean) starts
after lexical expansion and name resolution. The
[framed reader](../Vive/Compiler/Correspondence/FrameReader.lean) and
[Surface lowering](../Vive/Surface/Frame/Statements.lean) both call
`Surface.Frame.elaborate`. See `assumptions` under `sourceFramed` and
`sourceProgram` in the coverage report. These proofs do not independently
establish which static binding a forwarded name should select. For example,
if expansion selects an eight-byte layout where the author supplied a
two-byte layout, both writes may be in bounds. `nativeBounds` and
`nativeTransfers` can hold for the eight-byte write. Test the resulting
bytes, including the tail, against the intended layout.

An incorrect byte offset can turn a refusal into success. For a single
write of 513 as `u16le` at byte offset 3, expect `22 33 44 55 66 77`
to become `22 33 44 01 02 77`. On `22 33 44`, expect refusal and
unchanged bytes. A write at offset 0 would fit both views.

In the [parity example](../tests/integration/compatibility/1.0/parity.vive),
`odd` can pass the private `Digit` returned by `digit` back to `even`
without importing the type name. Coverage keeps the defining module’s
type for that local. Generated locals can also share a trailing type,
as in [`flushed_products`](../tests/integration/packages/ambient/client.vive).

The [reader for word expressions](../Vive/Compiler/Correspondence/Expression/Framed.lean)
checks each call in its lexical scope. In a file’s `namespace lane`,
`offset(x)` can name a sibling declared there.
[Two theorems](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean)
show that a matching prefix alone cannot redirect an ordinary call and
that an explicit import selection keeps its name.
A worker named literally in an imported family still belongs to the
family’s defining file.

In the [tasks package](../tests/integration/packages/scopes/tasks.vive),
`tasks.run` spawns `right`, which the module interface declares privately.
Coverage resolves the child’s call in the module that owns `tasks.vive`,
even though another file implements `right`.

Run `./dev coverage core/tests/integration/packages/scopes tasks.right`
to check that implementation. The [interface](../tests/integration/packages/scopes/api.vive)
declares the roles and exits. The [body](../tests/integration/packages/scopes/worker.vive)
supplies the slot names in `implements right in m seed out?`.
`sourceContract` checks the bound signature, including any renamed
takes, against the worker. `sourceEvaluation` interprets the labelled
body for this entry. Callers list it under `sourceProgram.workers.physical`.
The linked name distinguishes implementations that expand from the same
line. A cached frame alone cannot replace a missing interface.

`selectedLink` checks each inline byte literal against the destination
pool. That pool cannot verify the bytes a package initializer assigns
to a linked data symbol.
In the [ramp package](../tests/integration/packages/data/lib.vive),
`fill` calls `sample`, which reads `stride`. Both `selectedLink` and
`sourceProgram` report `unsupported` and identify that symbol.
Run `./dev coverage core/tests/integration/packages/data sample` to
see the same limit on `sourceEvaluation` in the worker that reads the bytes.

A mixed program has one meaning for each selected worker. The report
counts retained Surface bodies, Core procedures, generated bodies and
provider declarations.
Both executions use the same external replies. An opaque declaration
supplies a contract. Its code remains outside this proof.

In `if try type.size(m,word) then n = m`, the query assigns 8 to
`m`. That assignment always succeeds, so specialization can drop
the `else` branch. [Program alignment](../Vive/Compiler/Correspondence/Alignment/Graph.lean)
and [traversal](../Vive/Compiler/Correspondence/Iteration/Check.lean)
follow only the success edge for that assignment. The
[outcome proofs](../Vive/Core/CallFrame/Outcomes.lean) still allow
a checked operation to refuse and an opaque protocol to report failure.

A key operation can expand into several assignments and a library call.
The [layout proof](../Vive/Compiler/Correspondence/Selection/Layout.lean)
shows that the assignments form an ordered path from the original PC to
the call, preserving both continuations. A second theorem checks that
each row contains an instruction from its recorded source action.
If a callee is absent, the
[selection check](../Vive/Compiler/Correspondence/Selection/Expansion.lean)
still requires its call site to be unreachable in the assembled graph.

For `(if flag then left else right).value` with two copyable records, the
[framed reader](../Vive/Compiler/Correspondence/Framed/Values.lean)
checks the test, both assignments to the result slot and the read of
`value` from that slot. It can also check an index into a selected fixed array.

The [name resolution proofs](../Vive/Compiler/Correspondence/Framed/NameResolution.lean)
connect lexical place lookups, closure captures and nested bindings to
the Surface parser’s scope. For a local `step := fn(x:u8) => x +% n`,
the [framed reader](../Vive/Compiler/Correspondence/Framed/Closures.lean)
uses the types of `x` and the captured `n` to recover the result before
checking the lifted procedure. An `edit` block can also create a local
worker. Try `./dev coverage core/examples/page_log.vive measure`. The
worker name leads back to `measure`. Replaying the body must produce
that exact worker before the report counts it in `sourceProgram.workers.framed`.

The [call recording proofs](../Vive/Compiler/Correspondence/Framed/CallRecording.lean)
identify the target and operands that a call contributes to the lexical program.
When an imported fragment or declaration family calls a private helper,
the [framed reader](../Vive/Compiler/Correspondence/Framed/CallInputs.lean)
looks up the literal name in the template’s defining file. A name supplied
as an argument keeps the caller’s bindings. The
[worker reader](../Vive/Compiler/Correspondence/Sources/Readers.lean)
can then distinguish same-named helpers in the caller and the provider.
Binding frame layouts [preserves the lexical environment](../../proofs/lean/ViveProofs/Parser/Layout/Retained/Binding.lean)
for reading expressions. The [contract reader](../Vive/Compiler/Correspondence/Frame/Contract.lean)
uses the linked declaration scope to resolve ports and type arguments.
Package diagnostics use the package’s file labels.

The [header proof](../../proofs/lean/ViveProofs/Parser/Headers/Source.lean)
recovers the parameter sites from the substituted header. The
[binding proof](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Frame.lean)
distinguishes a local parameter, a free name and a type selected in
another scope.

In [`fan`](../tests/integration/objects/storage.vive), `box_new(move root)`
produces an owner for `box_take`. The `sourceFramed` check includes computed
inputs and enclosing `using` registrations in the caller’s fault cleanup
order. The caller skips slots already passed to the callee. An inner
refusal handler or a tested call preserves the enclosing registrations.
Inside a local function with a grouped input `..item:Row`,
`using item.data` registers that member for cleanup. A branch that
releases it directly can write `drop item.data`. The
[reader checks both paths](../tests/integration/source_forms/logical_calls/declarations.py)
even when the function captures an outer place.
A fresh result slot is vacant during its initializer. Along a straight
path, successive `using` initializers in local declaration order need no
`unwind` rows for the preceding results. The same holds if the procedure
first registers its last owning inputs in declaration order. A captured edit
or a later frame splice can introduce another owner, so the reader counts
only inputs whose position is known. In
[`backedge`](../tests/integration/source_forms/frame_places/unwind.vive),
a backward jump reaches a fault with `second` already live. The reader
keeps `unwind first` at the fault and the call to `stop` because the
registered owner must be released before `second`.

In the [indexed worker examples](../tests/integration/source_forms/logical_calls/places.py),
`g.value` names an owning input of `..g:Data`. The reader checks the
direct load and store at `g.value[0]` and the borrow of the captured
record field for `box.value[0]` in the same assignment. When a fragment
supplies the group name through a default syntax argument, the reader
also follows a `place` alias to the selected slot.

In [`opened_pin`](../tests/integration/allocators/pins.vive), the reader
follows the registered pair through its open fields. The consuming opening
registers `pins` for refusal. `replacement` owns its two pins separately
while the original fields are detached. Editing the pin
keeps its disposer attached. The earlier local worker writes the named
field while the pin is open. For a checked arithmetic trap, the proof
uses the registrations active at the failing operation.

`sourceFramed` [resolves grouped inputs](../Vive/Compiler/Correspondence/Framed/Phrases.lean)
inside a local function. In this [example](../tests/integration/source_forms/logical_calls/native_templates.py),
the fragment's module defines `type Small = u8`. The function passes its
`..Small:Meta` to the fragment as `syntax source`. Inside the fragment,
`Small.max` is 255, `source.max` reads the input named `max` and
`source.inner.bits.bits[0]` extracts the low bit of the input named `bits`.
If `rows.a` and `rows.b` name slice inputs, the reader checks
[`if first then rows.a[..] else rows.b[..]`](../tests/integration/source_forms/logical_calls/declarations.py)
as a loan of the selected input’s entire slice.

With `n:word`, `high := !(n <= 7)` can write the result of `7 < n`
directly to a Boolean slot. The [predicate proof](../Vive/Compiler/Correspondence/Predicates.lean)
checks both operands, the unsigned comparison and where the result goes.
It accounts for swapping the operands and reversing the test.
Both `if high` and `guard high` test `0 < word(high)`.
When a word receives `(state != 0) ^ (x != 0)`, each predicate
selects 0 or 1 before the word XOR. In
[`prefix_toggle`](../tests/integration/typed_lanes/words.vive) this lets
the C view reader prove the size or unoptimized worker.
For `pos := if last != 0 then count else 0` with words, a single
selection reads `count` or `0` after testing `last`. The proof checks
both choices and the value written to `pos`. Either arm can name
`word.min` or `word.max`. For a new word or an argument, a single
selection can also read a word field of an owner opened with `edit p(..)`.
When such a choice overwrites a word, each branch assigns the result.
The [examples](../tests/integration/source_forms/logical_calls/native_values.py)
read a field after editing its record in the test and skip a division in
the unchosen arm.

With the [generic identity function](../tests/integration/source_forms/logical_calls/scalars.py)
`fn id<T>(x:T):T => x` and `n:i8`, `sourceFramed` reads `-id(n)` as
signed 8-bit negation and follows its overflow exit.

When a choice returns a loan, `sourceFramed` [infers the lender’s type](../Vive/Compiler/Correspondence/Framed/Values.lean)
from the supplied values. In the [record example](../tests/integration/source_forms/logical_calls/scalars.py),
`Item(mark:true,data:owner.from(7))` and `Item(false,owner.from(n))`
both have type `Item<bool>`. Each arm lends the `data` field.
An initializer can select a field or element of a call result. For
a copyable `old:Box<u8>`, `sourceFramed` reads the addition in
`Box(value:id(old).value +% 1)` as `u8` arithmetic. It wraps 255 to zero.
In the [projected predicate example](../tests/integration/source_forms/logical_calls/constructors.py),
`Row(1,p).tag != false` gives a Boolean operand. The reader uses
the surrounding byte width for the sum.

For a test such as `guard old in 1..word.msb_mask` in
[`std.fixed_rows`](../std/fixed_rows.vive), `sourceFramed`
[reads both bounds](../Vive/Compiler/Correspondence/Framed/Membership/Syntax.lean)
and checks the comparisons against the interval. An `if` uses the
same rule. For `(&n) in (&n)..=tick(edit n)`, the reader checks
that the subject and lower bound keep their values across the edit.
For `x:word`, `x in 0..8` tests `x < 8`. The same rule turns
`x in 0..=limit` into `x <= limit` when `limit` is a word.
An empty set still reads the subject once and takes the
miss edge. The [membership proof](../Vive/Compiler/Correspondence/Framed/Membership/Patterns.lean)
covers that case, word equality chains and byte masks. A multiword
byte set selects one mask and extracts the bit in the same slot.
For a signed set, each branch reads the checked integer comparison
before the next test reuses its slots. With
`guard !(x in [-1 0 1])`, a match takes the refusal edge.

In [`utf8_string_remove`](../std/utf8_view.vive), `held` borrows the text.
When the reader sees `chars:Utf8Chars@held`, it resolves `held` to its
current slot before binding `chars`. The origin recorded by `sourceFramed`
thus follows the local borrow. In the [typed module example](../tests/integration/typed_modules/consumer.vive),
`Found(hit)` opens a `Search<owner>@view` result. The nested `Hit<owner>`
keeps the same lender slot when the reader binds `hit`.

For a [task scope](../../surface/spec/examples/tasks.vive),
`sourceFramed` [reads](../Vive/Compiler/Correspondence/Framed/Tasks.lean)
each worker’s inputs, the five ways a join can finish, the denial handler
and the results each `await` exposes. For a [single scalar result](../tests/integration/source_forms/logical_calls/results.py),
it checks the read at the worker's width and any widening into the receiving slot.
A scope needs a continuation only
when its body or its denial handler can fall through. For a [private input copy](../../surface/tests/concurrency/scopes/inputs.vive),
it checks disposal if a later argument fails and on either dispatcher exit.
It shares the numbering of worker formals and the layout of nested
byte windows with Surface.
`sourceTaskObservations` follows a worker's results through the generated
dispatchers, ticket issuance and consumption on ordinary returns.
`sourceInterleaving` checks schedule replay between the Reference graphs.
On an ordinary return, the [history of each launch](../Vive/Compiler/Correspondence/Tasks/History/Account.lean)
shows a denial with unchanged inputs and world or the interleaved histories
of both workers followed by a single join. Each worker has its own
address in the tree, even when both call the same procedure.
None of these checks guarantees termination or native scheduling.

For `edit.call`, `split.call` and `ranges.call` inside a fragment,
`sourceFramed` [checks the handler](../Vive/Compiler/Correspondence/Framed/CallRecording.lean)
at the site of its token. A literal names a procedure in the fragment’s
defining scope. A substituted name keeps the scope of the argument.
The [imported example](../tests/integration/packages/import_templates.py)
uses both in one expansion, with private handlers that share names.
For a [named state argument](../tests/integration/source_forms/frame_places/inputs.py),
the check expands the group with the caller's field visibility to locate
its slots. For an edit, split or ranges request with `..`, the
[binding proof](../Vive/Compiler/Correspondence/Framed/EditCall/Dispatch.lean)
matches the remaining roles to the selected handler's field names in order.
The resident or two child windows are supplied by the store.
Within `..`, the replay takes optional inputs from the declaration and
records any typed slot initialized for a default before dispatch.
In a complete `invoke` frame, an unqualified physical input lends its
named slot. A later operand can update that slot before dispatch.
A scalar `view` or `val` input keeps the value it read earlier.
For [a word read from a host field](../tests/integration/source_forms/logical_calls/arguments.py),
`sourceFramed` checks the accessor and observes the value in its result
slot. The same check covers `h.child.value` and a `value` argument
supplied by `..h.child`. `Framed.PlaceScope.field_iff` describes paths inside ordinary
records. The external accessor remains trusted. Replay
uses the literal value for an immediate word, including an `edit` role
that Core verifies is read-only. The [`bumps` example](../tests/integration/source_forms/frame_places/inputs.py)
covers a write on refusal and a pair of joined workers.
In [`times_three`](../../surface/tests/inference/private-numeric-generics/repeated-read.vive),
the generic call `sum(x, x, x)` passes `x` and two copies of it.
`sourceFramed` checks each copy at the instruction that creates it
and proves that all three arguments keep the values read earlier.
For [`copied_arguments`](../../surface/tests/programs/scalars.vive),
run `./vive coverage surface/tests/programs/scalars.vive copied_arguments`.
The emitted call passes two pointers to separate scalar compound literals
initialized from the same input. The mixed numeric reader checks the
carrier and source of each copy. `renderedWorker` follows the call group
and `renderedExport` also checks admission and publication. Neither
temporary lends the caller's original object for writing. For a
[tuple of results](../tests/integration/integers/kernels.vive), try
`./vive coverage core/tests/integration/integers/kernels.vive step_pair`.
The first copy increments independently of the second. On success the
function returns the original input and a difference of one. On refusal
both result objects retain their previous values.
After `item := n`, refusal of `slots.put(rows, n, item)` leaves
`item` equal to `n`. [Command replay](../Vive/Compiler/Correspondence/Homes.lean)
can use that equality in the refusal branch. It accounts for writes on
both exits of a procedure such as [`change(edit item)`](../tests/integration/source_forms/logical_calls/places.py).
In `invoke`, [`frame_ordered`](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)
places each labeled override in the declared range and preserves
the surrounding operands. When each group occupies one argument,
[`grouped_ordered`](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)
relates every individual slot to the operand at its original position.
For joined workers, [`worker_ordered`](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)
shows that replacing the individual operands reconstructs any complete
row with the same storage markers, followed by hidden closure inputs.

A Surface operand such as `%Rate` selects storage bound to that frame
declaration. A grouped position in `..` also requires the matching
declaration. To assemble a new frame in its defining file, pass
individual places in field order. Imports and re-exports retain the
original declaration. Forwarding does not give access to a hidden
member, even for a value parameter.

In the [captured debit](../tests/integration/source_forms/frame_places/inputs.py),
two stored methods forward `%Rate` alongside two explicitly named
operands. The marker selects the original members. The names select
a local parameter and a local variable.

A place alias for a record field follows the same rule. In
`projected_inputs`, `place base = price.base` lets `..` supply
`price.base` to the physical parameter of `collect`. The later
argument edits that field before the call. The callee updates it again
on both exits. The nested `bill` reads the updated base and the
additional fee through a scalar alias.

In `encoded`, `rows[..1][seed & 1].bits` selects a stored word.
The physical call edits it on both exits. Index 1 falls outside
the window even though the array holds two entries, so the caller
fails before `collect` runs. `steps[0].bits` computes a word
from a `u32`, so it supplies that value. To read a word when the
argument is reached, use `word(rows[..1][seed & 1].bits)`. To read
it before preparing any arguments, bind
`prior := rows[..1][seed & 1].bits` first. The callee can then edit
`prior` without changing the row.

In `receipt` the same `..` supplies a shared scalar loan and a
buffer. Just as when naming both places, `tally` sees the earlier
base through an implicit loan and reads the original buffer without
copying it. The value expression `read_base(..,bump(edit base))`
reads the indexed place again before the second bump. Explicit
`&base` conflicts with the edit in the later argument. To lend an
original noncopyable field to a reference parameter in a value
expression, borrow it explicitly, as in `show(&stock)`.

Each individual parameter uses its selected place in argument order,
including when preparing joined workers. In `captured_timing`, the same
marker supplies a value and then an editable place. Starting at 3,
`charge` receives 3 for `first`. An intervening call has increased
`current` to 103. The `src => saved` writeback publishes the result on
success and leaves `saved` unchanged on refusal. To read the new value
in both positions, call `shift` before `charge`.

A stored method that lends a physical input needs a writable
receiver, including for a joined call. If the callee only reads the
place, declare the parameter `view` or `val`. In the second timing
example two moving workers relay `%Coin`. Only its original rate
moves into the till, where `buy` edits it.

Surface and the framed reader share the [marker binding rule](../Vive/Surface/Frame/Closure/Environment.lean).
The proof checks the resulting operands against the installed commands.
The expected debit and refusal are tested separately.

The [`selected` example](../tests/integration/source_forms/frame_places/inputs.py)
combines a named group, a window, an edit and a computed input.
Result and grant positions refer to the expanded physical declaration.
A complete Surface call binds its places separately from its protocol
selectors. The original callee determines the inferred grants.
[Command replay](../Vive/Compiler/Correspondence/Order.lean)
compares the installed cut on ordinary calls and the written assertions
on each joined arm. [Specialization](../../proofs/lean/ViveProofs/CoreSyntax/Call/Reify.lean)
preserves the written grants alongside the concrete operands and continuation.
A logical caller can infer the type of a fresh destination on either
side of the group. A named role such as `places row:q.Item` selects the
same imported type for a fresh call result or `slots.take` destination
as for `let row`. The [module example](../tests/integration/typed_modules/check.py)
uses the result types to select two implementations of `build`.
When `sourceFramed` is proved for a logical call,
[`CallOutputs.Delivered.worker`](../Vive/Compiler/Correspondence/Framed/Delivered.lean)
identifies a worker slot for every bound result on the exit. If the slot
has no window parent and returns a value, the destination holds that
value when publication finishes.
For read-only and value inputs,
[`widened_ordered`](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)
shows that each changed operand comes from the selected integer
conversion at the same position. Replay retains the original
forwarding and records the conversion before the call.

An exclusive child such as `right` in a `split.call` has a shared
backing owner and its own start and count. When `flip(edit right, 1)`
passes that child to another worker, `Framed.InvocationPlan.Targets.child`
checks that the first three arguments are the owner and both coordinates
of `right`. For `flipBoth(edit right, edit left)`,
`Framed.InvocationPlan.Targets.children` checks the shared backing slot
and both start/count pairs in call order. The
[worker signature](../Vive/Compiler/Correspondence/Framed/ChildForward.lean)
maps both child names to that slot and places the remaining inputs and
results after the four coordinates.

For `flip(edit right[lo..hi], 1)`, `sourceFramed` checks the adapter's
receiver, relative offset, count and remaining operands. The same check
applies to a window of an owning buffer. For two leading children,
`visit(edit right[a..b], edit right[c..d])` checks the common parent
and four relative endpoints in argument order. If a worker also edits
a word used as a bound, the call passes the captured cut separately.
An adjacent prefix `[..cut]` and suffix `[cut..]` can use one split
when no later operand may edit the parent. If a later operand appends
a row, the suffix still ends at the length it observed earlier.
`Request.adjacent` proves that at a given parent length the split and
the equivalent four endpoints grant the same windows or refuse together.
The [grant proof](../Vive/Compiler/Correspondence/SlicePair/Caller.lean)
behind `sourceSlicePair` checks bounds against the live buffer length
or the enclosing child's count. Each adapter calls the selected worker
directly with the accepted windows at their absolute positions. The
proof covers both worker replies in the Reference machine.
The [serial callback theorem](../Vive/Compiler/Correspondence/Framed/PairCall/Serial.lean)
recovers the caller's entry and observation history once. It checks
each resident edit or child grant at the reached position against that history.

For an ordinary window call, Surface checks bounds before moving an
input that the handler consumes on refusal. A failed check there leaves
the input with the caller. A raw `split.call` or `ranges.call` can transfer
the input first. If the adapter itself refuses a grant, the
[disposal proof](../Vive/Compiler/Correspondence/SlicePair/Disposal.lean)
checks the direct releases against the handler's physical refusal mask.
The adapter releases the live ordinary slots omitted by that mask in
reverse argument order. All other slots and the provider state stay
unchanged. With no releases, memory also stays unchanged. Consult
`sourceOwnership` for slot ownership.

When `keys` is an inline array, `at(row.keys, i)` can lend it from
a read-only record or a shared reference. `sourceFramed` follows the
[field loan](../Vive/Compiler/Correspondence/Framed/Grants/Image.lean)
to the `T[]` argument. With `rows[j].keys`, the caller first checks `j`.
An explicit `&row.keys` must supply a descriptor of the
[whole referent](../Vive/Compiler/Correspondence/Framed/CallSyntax.lean).
For an explicit `&x` or `&row.field` input, the
[custody check](../Vive/Compiler/Correspondence/Framed/Custody/Flow.lean)
follows the acquired loan to every consuming instruction aligned with
that source call. Another arm can lend a different place through the
same slot. Each call has its own proof of the value received.
If a later operand edits an earlier scalar, the
[condition proof](../Vive/Compiler/Correspondence/Framed/ConditionReads.lean)
follows the original value across any renewed field loans to its snapshot,
then follows the snapshot to the comparison. The
[call proof](../Vive/Compiler/Correspondence/Framed/Staging.lean)
uses the same operand positions to verify evaluation order.
For `combine(n, peek(n, depth))`, the
[reader](../Vive/Compiler/Correspondence/Iteration/Cells/Parents.lean)
can follow `n` in place through local workers, including recursive
calls. It checks their instructions and the argument slots receiving
`n` on each call. For a primitive instruction, the
[slot rule](../Vive/Core/ScalarInputs/Forwarding.lean) lists the
slots the instruction may replace. It proves that a slot is retained
when the list is known and excludes that slot. Bank operations use
the caller’s separate bank and cleanup rules.

The same rule follows copied values, hoisted literals and callback
coordinates in `sourceSlicePair`. A worker can edit a mutable
window’s bytes while preserving its parent descriptor.

A C provider returns an opaque frame. In an ordinary
result call without a scoped callback, a retained input with copy and
forget permission crosses that boundary in its own slot. This keeps the
original value available even when `peek` forwards it to the provider.
Loans and complete frames keep their storage. Safety still depends on
the provider honoring its contract.

For a [generic input](../tests/integration/object_views/README.md), the
caller can infer the element type from a copied selection. The reader
tracks that copy and keeps edits tied to the original place.
For [nested constructor inputs](../tests/integration/source_forms/logical_calls/constructors.py),
`sourceFramed` uses the field types of a selected element even
when it appears inside another argument. With `x:u8`,
`Box([Pair(x,1),.(0,1.25)][1])` supplies a `Pair<u8,f64>`
inside the box. Looking up that type does not evaluate the index.
In [`deque_run`](../bench/owned-collections/deque.vive), either arm of
an `if` expression pops a `Value`. The reader infers that result type
from the type of `edit queue` in each arm.

In a [tuple match](../tests/integration/source_forms/logical_calls/results.py),
a worker returning two values of the same open integer type links their
positions. A `u8` in the first position can give a predicate in the
second position its width. Another worker can use that width for its
second result and a field of `Cell(4)` together. Reordering disjoint
arms keeps the specialization, including any edit made before a
conversion refuses. To select a wider specialization, give the worker
explicit type arguments.

For an indexed result such as `return rows[j].keys`, the receiving type
selects an array value, a loan of the stored sequence or an object-view
projection. The [reader](../Vive/Compiler/Correspondence/Framed/Storage.lean)
tracks the indices and field path. After a successful `items[i]`, a
loan needed only by `on fail` can end before the cell is copied.
The [cell proof](../Vive/Compiler/Correspondence/Framed/Indexed/Cells/Response.lean)
accounts for each released slot and checks that the cell loan survives
until the copy. A packed projection uses the
[byte geometry](../Vive/Compiler/Correspondence/Selection/Instruction.lean)
of the selected field. The [origin checks](../../proofs/lean/checks/SharedResult.lean)
also follow the loan through a cell that owns a buffer.
When a window and stored input can both lend the result,
[`sharedPath_loan`](../Vive/Core/Loans/Shared.lean) shows that every
element loan on an accepted step shares its source’s octets.

In an [indexed update](../tests/integration/source_forms/logical_calls/packed.py)
such as `rows[i].data[lo..=stop].u16be[shift(edit i)] +%= 3`,
`sourceFramed` checks that the window opens before the offset runs.
For an inline array of rows, the [reader](../Vive/Compiler/Correspondence/Framed/Statements.lean)
checks that the editor uses the original row and both saved cuts.

For a [tuple assignment](../tests/integration/place_values/values.vive)
such as `pos, part = segment(data, pos)`, the call can place the borrowed
`part` directly in its destination while staging the new `pos` elsewhere.
`sourceFramed` checks that the loan stays open until the caller finishes
publishing the other results. The loan can then end at its last use.
When a callee returns `old, (if first then row.a[..] else row.b[..])[i]`,
an earlier call may have renewed the field loans. The
[return proof](../Vive/Compiler/Correspondence/Framed/Published.lean)
locates each operand after that setup and checks the order and value
of every publication.

For an unused result such as `unused := if pick then &n else checked(right)`,
a generic call can trigger a second check of the concrete graph. The
[loan planner](../Vive/Core/Check/LoanLiveness.lean) preserves existing
releases if the refusal edges are unchanged. The checker verifies both arms, and
`sourceProgram` compares the reachable releases. The
[caller](../tests/integration/source_forms/logical_calls/scalars.py) can
edit `n` afterwards. If `checked` refuses, the edit is skipped.

For `value := right[i]`, `sourceFramed` checks that the [cell loan](../Vive/Compiler/Correspondence/Framed/Indexed/Cells/Layout.lean)
uses the view opened with `right`’s bounds after evaluating `i`.
For `right[i].count += n` it follows the same bounds, saved index and replacement through the
[bounded editor](../Vive/Compiler/Correspondence/Framed/Indexed/Edits/Child.lean)
on both exits. A call such as `append(edit row.values, &row.count)`
selects both fields of the same row in its handler.
When an editor splits a resident field into several windows,
the [framed reader](../Vive/Compiler/Correspondence/Framed/CallResults.lean)
checks the intermediate grants in each editor and the final call.
For a nested edit,
[`Partition.editor`](../Vive/Compiler/Correspondence/Framed/Grants/Partition.lean)
compares each child store and index with the lexical selection. It traces
each argument back to the frame that bound its resident. The same name
can denote a collection in an earlier frame. The field and both saved
window coordinates must match the original call.
For the other inputs, result destinations and captures, the reader
checks the operand supplied by the caller and its passage through each
editor. A frame marker occupies one position per member even if the
callee declares those slots individually.
In a [tested edit](../tests/integration/source_forms/logical_calls/windows.py),
a shared prefix can become too long after another operand edits the cut.
The caller checks that prefix with the original bound before transferring the row.

In the [indexed row update](../tests/integration/source_forms/logical_calls/windows.py),
`Ledger<N>` derives `copy forget`. When choosing the fixed-array editor,
an `integer` or `float` bound on `N` supplies both permissions for its fields.
For the tested `u8` worker, `sourceFramed` follows the replacement of
`rows[k].first` and the refusal when `k` is out of range.

For a [nested edit](../tests/integration/objects/packets.vive) such as
`exchange_image`, the [native planner](../Vive/Core/Native/WorkerPrototype.lean)
can expose a private indexed edit at its only call site. If the caller
already selected from the same store, GCC and Clang can then reuse that
selection even when optimizing for size. The emitted C retains the checks.

An opaque record can grant field access with `open in client.vive`.
For an indexed edit in that client, the [field proof](../Vive/Compiler/Correspondence/Framed/Indexed/Edits/Workers/Names.lean)
uses the declaring and issuing files of both the editor and the record.
Each declaration must be issued in the file where it was authored for
the grant to apply.

In `set_hi(rows[i].values, edit rows[j].values)`, the first argument
captures the array before the second selects a resident to edit. If
`set_hi` takes a shared view, the [callback proof](../Vive/Compiler/Correspondence/Framed/EditCall/Serial.lean)
ties the descriptor to that captured array at the call. The same proof
covers a reference to a [captured scalar](../tests/integration/source_forms/logical_calls/places.py).
In `paint(rows[i].a, bump(edit i), edit rows[i].b)`, the shared
`&word` input refers to the saved value of `a`. For
`set_hi(dst[..n], edit rows[j].values)`, the reader checks the
window opened by the caller before dispatch.

For `head(xs[first..last])` and `invoke head(xs[first..last], x)?`, a
`span` parameter receives a range of words. A proved `sourceFramed` report
ties the [span and its endpoints](../Vive/Compiler/Correspondence/Framed/Grants/Image.lean)
to the source storage at the successful opening. If the compiler
replaces `i` with `first` after `i := first`, the
[copy analysis](../Vive/Compiler/Correspondence/Homes.lean) must show
that the opening uses the captured value on every path to the call.

In [`copy_cell`](../tests/integration/object_views/access.vive),
`cells[0] = tail[0]` ends the shared loan of `tail` after reading it.
`sourceFramed` follows the finite sequence of local transfers to the
[typed store](../Vive/Compiler/Correspondence/Framed/Indexed/Serial.lean).
On the serial Reference machine the store uses the saved indices and
updates the receiver after any required loan cleanup.

A call can also edit rows in different stores. In
[`images`](../tests/integration/objects/packets.vive),
`pair(edit a[0].left, edit b[index].right, ..)` captures two indices.
When paths share a parent, as in `exchange_image`, the caller saves the
parent index once. The compiler and reader use the same
[editor argument layout](../Vive/Surface/Frame/ResidentRows.lean).
Monomorphic callers in a module can share an editor for the same
callee, slot types, projections and staged grants. For a specialized
callee the [applied type arguments](../tests/integration/source_forms/logical_calls/places.py)
also identify the editor, even if no frame slot uses those types. Each caller supplies
its own indices and bounds. On reuse within a caller, the reader compares
the physical header, locals and instructions with the earlier body.
A [nested view edit](../tests/integration/source_forms/logical_calls/places.py)
can forward a result directly to a vacant slot in the caller's entry
frame. When the caller stores a result in a local, the outer adapter
stays local too, so Clang can eliminate copies of untouched fields.
The example uses the same name for a callee result and a caller local.
It checks writeback and padding on both exits.
The [nested window example](../tests/integration/source_forms/logical_calls/windows.py)
uses one editor for two cuts of `data` and another for `spare`.
`sourceFramed` independently follows the index evaluations and checks
each selected editor’s arguments and both exits.
For a lexical function, the reader includes captured places in the lifted
signature before checking the selected editor. Private resident and bound slots stay live on both exits.
When an [indexed invocation](../tests/integration/source_forms/frame_places/inputs.py)
passes a declared or captured frame, its original member places supply
the generic input and result types. When the group boundaries align, the
editor keeps the callee’s declared states. If the caller groups the same
positions differently, the editor uses the selected individual slots and
projects both exits through them. Each slot keeps its type, ownership and
live state.
[`Retains.exits`](../Vive/Compiler/Correspondence/Framed/Indexed/Edits/Workers/Origin.lean)
proves that every uniquely named input or output forwarded to the worker
has the live state required by the original mask on each exit.
A transferred input can still return in the same physical slot. In
[`note_pin`](../tests/integration/allocators/pins.vive), the editor takes
a pin and releases it even if `note_page` refuses. The selected row
stays live on both exits. Neither exit returns the pin.

In the same file, `child` calls
`state_store(edit roots[0].children, 0, node(0))`. The caller writes
the index into `children` to a separate slot after `node(0)` returns.
The proof that this index is zero is independent of the host reply in `node`.
Surface also supplies literal bounds and declared inputs just before
`edit.call`, `split.call` and `ranges.call`. The reader checks each
decimal or hexadecimal word at the call. Core checks read-only use
of literals for editable and unmarked `proc` parameters. It also
checks arguments after a frame group such as `%Pair`, which can
occupy several slots. For these arguments `sourceFramed` can remain
unsupported if a host previously received the same word.
In the [receipt example](../tests/integration/source_forms/logical_calls/places.py),
`edit.call(charge,due,index.row,%Price,price,%Price)` selects the row
from a captured record. The handler receives a copy of the captured
price, the local `price` and a loan of the captured price.
When Core projects a captured field for a storage callback,
[`Projection.Ready`](../Vive/Compiler/Correspondence/Framed/EditCall/Dispatch.lean)
checks its declared path and that the copy or loan remains available
until the call. The `sourceFramed` check matches each argument by position.
For storage calls that use a declared handler’s parameter modes, the
[handler theorem](../../proofs/lean/ViveProofs/Surface/StorageInputs.lean)
proves that Surface can replace a word with a slot only for a bound
or a read-only or by-value input in the expanded signature. Protocol grants
stay in the written row and occupy no storage position.
For an indexed editor, `StorageInputs.editor` proves that each replaced
literal supplies the index or a slot the generated worker requires
to be read-only.

When selection fails, [`sourceResidentEdit`](../Vive/Compiler/Correspondence/ResidentEdit/Refusal.lean)
checks every drop against the adapter's refusal exit. It proves that
the serial Reference machine releases the omitted live inputs in
reverse parameter order and returns the other inputs unchanged without
calling the handler. The [two-owner example](../tests/integration/source_forms/logical_calls/places.py)
distinguishes a missing resident from refusal after editing it.
When a lexical alias selects a store or index, the reader checks that
the operands for a resident probe or omitted endpoint resolve to the
saved slots. Rows can have different lengths, so checking the correct
row also matters when both indices are valid.
[Shadowed places](../tests/integration/source_forms/logical_calls/places.py)
In [`shared_first`](../tests/integration/tooling/forward.vive), the
first operand borrows `&b[j].first`. The reader checks that a later
edit of `b[j].second` uses the same saved index, even though the
intervening operand edits `a[i].first`.
In [`selected_operand`](../tests/integration/objects/storage.vive), a
nested call takes the read-only index `i`. The caller saves the row
index before evaluating the column or the next argument. `sourceFramed`
checks that the saved index survives until the row opens.

In [`copy`](../tests/integration/tooling/forward.vive),
`joined(src.first, src.second)` passes a reference to a copy of the
first field. `joined(..src)` lends the field itself.
`sourceFramed` follows the [captured value and its reference](../Vive/Compiler/Correspondence/Framed/PreparedReference.lean)
through call preparation. Starting with `x = 3`,
`joined(x, advance_word(edit x))` supplies a reference to 3 and a
second argument of 4. In `sampled_float`, the first argument borrows
the saved `f32` before the second flips the sign of `x`. The bitwise
XOR of the two encodings is `0x80000000` even for a NaN.

In `lane[i] = move i`, the index is saved before the move vacates `i`.
The [copy analysis](../Vive/Compiler/Correspondence/Homes.lean) tracks
the saved value through the move. This lets `sourceFramed` check a store
that uses the destination of the move for both the index and the value.
Two live Boolean slots initialized to the same literal are interchangeable
when reading [`a ^ b`](../tests/integration/source_forms/logical_calls/native_values.py).
The proof follows their equality until a write changes either slot.

The [SSA builder](../Vive/Core/SSA/Builder.lean) preserves the identity
of each layout query when it specializes a procedure. For instance,
`sizeof<T>()` and `alignof<T>()` both yield 2 for `u16`.
`selectedLink` can still match a comparison of those
two results to the comparison in the generic body. The same rule
covers `all_bits_valid<T>()` and view stride. Folded arithmetic keeps
its literal value, so a loop over fixed-width cells can still use
that width when selecting a lane map.

A generic integer cast can read a slot that becomes a register argument
at a concrete width. Both forms respect the same field scope. In the
[scalar tests](../tests/integration/source_forms/logical_calls/scalars.py),
`total<T:integer>` updates `pair.left` and reads `word(pair.right)`.
At `u16`, `selectedLink` matches the cast of the preserved sibling.

A wrapping word shift with two literal operands can produce a literal
without a temporary. In [`shifted_mask`](../tests/integration/integers/kernels.vive),
`(1 <<% 127) >>% 124` shifts by 63 and then 60, yielding 8.
`sourceFramed` checks both literal results and the overflow guard on
the subsequent addition.

A generic numeric instruction retains each slot, literal and type bound
in operand order. [Selection](../Vive/Compiler/Correspondence/Selection/Instruction.lean)
reads that list at the caller’s type. For `5 - x`, it rejects a worker
that computes `x - 5`. In [`constant32`](../tests/integration/integers/generic.vive),
`fp.from_bits raw 1065353216 large` needs no refusal edge. At `f32` it
reads the literal, which fits in 32 bits. At `f64` it reads all 64 bits
of `large`.

A `val` input has a working copy.
The checked operation may read the original input until the copy changes.
If `a` changes before `a < b`, the comparison can use the copy of `a`
and the incoming value of `b`.

The graph has one worker for each selected tuple of type arguments.
A `product<T:float>` can appear twice.
`sourceProgram` binds its original signature to each requested precision,
whether the call spells `product<f32>(x, y)` or infers the precision
from the operands. The `workers.framed` count includes both bodies
when the entry reaches both binary32 and binary64 implementations.

An ordinary frame and its lexical functions share one reading of their
enclosing body per interpreter. The [source catalog](../Vive/Compiler/Correspondence/Catalog.lean)
keeps the Surface observations and the independent symbolic program separate.
A Lean proof ties each delayed result to its reader at the defining file.
Group layouts can depend on linked names, and projected child windows can
depend on the selected type arguments. Each graph still checks the commands
of each selected worker with its own types and bindings.

In [`next_step`](../tests/integration/integers/kernels.vive),
`guard step != 0` accepts a negative `i16`. `sourceFramed` checks the
signed comparison with zero and the refusal when they are equal.

A guard with `&&` or `||` branches directly to the next statement or
to refusal. In [`bits_read`](../std/bit_reader.vive), the zero-width
check `pos == 0 || (pos - 1) >> 3 < src.len` skips the subtraction
at zero. Otherwise, the byte holding the preceding bit must exist.
`sourceFramed` [follows both edges](../Vive/Compiler/Correspondence/Framed/Branches.lean)
with either an explicit `else` target or the enclosing refusal path.

An inline `on fail` or `using on fail` handler uses the bindings in
scope at its declaration. The [independent reader](../Vive/Compiler/Correspondence/Framed/Statements.lean)
places its instructions after the ordinary exits, so a successful path
spends no Reference fuel jumping past the handler. A propagated refusal in the
handler reaches the enclosing refusal path.

An ordinary expression propagates refusal to its active handler.
With `[trap]`, `sourceFramed` checks where a failed integer operation
goes. In `nonzero(x) + 1`, a refusal from `nonzero` can reach `on fail`.
If the addition overflows, the procedure faults even with that handler.
The same rule applies to narrowing conversions in an
[imported function](../../surface/tests/inference/public-numeric-schemes/README.md).

For a public record `Tiny` with a field of private integer type
`Small`, write `Tiny(.(n))`. The field supplies the conversion's
destination type. This checks the same value under the same arithmetic
policy as `Tiny(Small(n))` where `Small` is visible.

For `f32(i32.from_bits(x))`, `sourceFramed` checks that the graph
reinterprets the low 32 bits as a signed integer and rounds that
integer once with `fp.of_word`. This also handles −2³¹.

For `src:slice<u8>`, `read src[0] u8(start)` reads from the slice directly.
For `row:u8[8]`, `write row[0] u32be(7)` borrows the array as a mutable
byte view. `sourceFramed` follows that view across
[consecutive fields](../Vive/Compiler/Correspondence/Framed/Sequences.lean).
For `row.u32(endian)[1] = row.u32be[0]`, it checks that the value is read
before the mutable loan opens and that `endian` selects the write order.

In [`byte_copy_range`](../std/byte_copy.vive), the byte map has no
logical procedure header. `sourceFramed` checks the source and destination
windows and the single word result at the call. `sourceProgram.workers.physical`
lists `byte_copy_bulk` when the reader recovers the byte map and its mapper.

In [`loan_items`](../tests/integration/objects/storage.vive),
`buffer.repeat items 3 seed ?` passes the count through a temporary slot.
`sourceFramed` checks the count and the seed at the call. On success,
`items` holds three copies of `seed`. For a buffer of words, a literal
can also supply the seed. For example, `buffer.repeat rows 3 0x2 ?`
produces three copies of 2 even if an earlier host call took 2 or 3.

When a call takes a range of an owned array or buffer, `sourceFramed` follows
the full element loan and each range passed to the callee. In the slot pool,
`order_rows(edit rows[1..], first second)` lends all of `rows` and passes
its last `rows.len - 1` elements. [`split_pairs`](../tests/integration/object_views/access.vive)
reads a prefix and edits a disjoint suffix through the same full loan.
The reader checks each cut in elements and the corresponding byte stride.
For a [literal window](../tests/integration/source_forms/logical_calls/windows.py)
like `"A.B"[i,1]`, the reader matches the decoded bytes to the caller’s
static descriptor and checks the bounds. Two spellings of the same
bytes can share a descriptor while each argument keeps its own bounds.
For a [byte grant](../tests/integration/source_forms/logical_calls/windows.py)
such as `seed(edit data[..])` on `u8[4]`, it checks the opening that
converts an element count to a byte length.
On either exit the caller restores the buffer when the loan ends, including
edits the callee already made. [Collection example](../std/tests/collections/orders.vive),
[grant check](../Vive/Compiler/Correspondence/Framed/Grants/Check.lean),
[restoration proof](../Vive/Compiler/Correspondence/Framed/Grants/Settlement.lean).

In this [indexed call](../tests/integration/source_forms/logical_calls/results.py)
with `rows:u8[4][2]`, `sourceOwnership` proves that
leaving the array live on return loses no owned value. The
[inventory proof](../Vive/Core/Reference/FrameOccupancy/Inventory.lean)
follows the element through every inline dimension. An array of buffers
still needs to be transferred or disposed of.

A tested call can read `data[..n]` and edit `data[n,n]` when
`data` is a mutable byte view, an octet array or a byte buffer.
Call preflight checks both ranges. A private worker lends them together
using `borrow.place` to return each prepared descriptor intact. When an
empty window accompanies a whole byte or typed view, the whole operand
passes through preflight with its original address and length. The
[projection proof](../Vive/Compiler/Correspondence/Framed/Grants/Siblings.lean)
follows each descriptor to the caller’s next invocation.
In the [matched copy](../tests/integration/source_forms/logical_calls/windows.py),
an oversized range takes the caller’s failure path before the copy starts.
If the copy writes before refusing, its error arm sees both the error and the write.

In [`window_fields`](../tests/integration/object_views/access.vive),
the caller opens `packets[lo..hi]` and projects a field of that view.
For a [resident in a buffer window](../tests/integration/source_forms/logical_calls/windows.py),
the [grant reader](../Vive/Compiler/Correspondence/Framed/Grants/Path.lean)
uses the opened slot as the receiver. Rebuilding the path recovers
the written range, subscript and field selectors. If a closure lends
`edit rows[i].data[cut..]`, `sourceFramed` checks that it captures
`rows` for editing even if it lends a shared prefix first.

[`storage_iff`](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/StorageCall/Children/Typed.lean)
shows that a resident or child call records its type arguments and protocol cut
on the original line. [`loweredMetadata`](../../proofs/lean/ViveProofs/Diagnostics/Signatures/SliceLines.lean)
shows that selecting an exclusive worker preserves the cut.
For a completed protocol step, [`scheduled_keeps` and `scheduled_writes`](../Vive/Core/ScalarForwarding.lean)
prove that only a receive destination can change. Loop, transfer and child-window
proofs use this rule. It makes no progress guarantee.

Typed call windows count elements. [Preflight](../Vive/Core/Reference/Preparation.lean)
bounds each projected interval in bytes given the descriptor’s stride.
[Sibling separation](../Vive/Core/Reference/WindowSeparation.lean)
covers both ordered element ranges and an empty window alongside the
whole view. The [record examples](../tests/integration/object_views/access.vive)
compare synchronous and parallel calls on padded records. A rejected
cut never launches either worker. A launched sibling can still edit
its range when the other refuses.

In `fork_edges`, a generic helper returns three mutable windows of
`u32`. The caller reads the middle length before dispatching on the
outer two. The [separation check](../Vive/Core/Reference/Interleaving/FieldSource.lean)
traces the windows used in calls, projections and returns. It checks
that the byte ranges of the two workers stay disjoint through preflight,
later slot changes and every successful return of a wrapper, using
each window's own element width. In `fork_middle`, the helper splits
each half again and returns the two inner windows. If both children
stay inside one half, the check can keep that half's separation
from an untouched sibling. A helper may also return two fields of a
record. The checker compares their byte ranges even when their widths
differ or the caller selects different rows.

When a split divides a field, the checker remembers which field
contains both halves even after the original loan ends. In
[`test_workers_on_a_split_field_and_its_sibling`](../tests/integration/source_forms/logical_calls/windows.py),
`choose` returns a read prefix and editable suffix of `pages[j].left`
and the whole of `pages[j].right`. The split separates the two halves.
The field offsets separate each half from `right`. A helper can
exchange distinct fields and preserve their separation. When branches
return different fields of the same lender, the reader can still
prove that the result stays within that lender.

If pairs alone cannot justify the calls in a body, the reader follows
each returned window back to its named lender. It checks containment
at every successful return, including through wrappers, with the input
and output strides. This also works for a single typed suffix with a
computed offset. Workers borrowing from different surviving inputs rely
on the caller's exclusive-input requirement. A tuple can also partition one
input and return a window from another between the parts.

A helper can declare `x y:mutview<T>@a|b` and exchange the two
lenders. The reader checks that any byte shared by `x` and `y`
would have to belong to both `a` and `b`. The caller rules out
that overlap using exclusive inputs or a split it has established.
In [`test_workers_on_exchanged_lenders`](../tests/integration/source_forms/logical_calls/windows.py),
two calls reorder record windows before a wrapper returns fields
of different widths. If both call exits lead to the same instruction,
the reader publishes new grants there only when the ordinary call
has no window preflight and the callee has no failure return.

For a tuple such as `return rows[..a], rows[a..b], rows[b..]`,
the compiler and framed reader use the same [source partition as a call](../Vive/Surface/Frame/CallScope/Siblings.lean).
The reader recovers each grant's operands, both exits and the final
result places from the lexical body. For sibling grants in the caller,
[`issueArguments_exact`](../Vive/Compiler/Correspondence/Framed/CallInputs.lean)
checks the parent and both saved coordinates independently of the
partition algorithm. It traces each changed operand backward through the
issued commands, including tuples that publish their loans without another
call. An uncut relay keeps the descriptor. A cut can count from the
original base through whole descriptors or zero-offset prefixes.
Given the saved coordinates and successful descriptor transfers,
[`Partition.delivered`](../Vive/Compiler/Correspondence/Framed/Grants/Partition.lean)
proves that the resulting descriptor is the requested cut of that parent. Each temporary prefix counts the
original parent’s elements even if a result uses wider packed cells.
For windows passed directly to a
callee, the [grant proof](../Vive/Compiler/Correspondence/Framed/Grants/Siblings.lean)
follows the successful grants of earlier prefixes. A prefix begins at the
original address. The child's captured offset and length select the same
descriptor on that prefix and the full parent, including an empty child.
A typed `view<u8>` cut within a byte prefix keeps the parent’s byte offsets
even when another child has wider packed cells.
For repeated cuts of an indexed array field, the reader finds the first
projection and [proves](../Vive/Compiler/Correspondence/Framed/Grants/Received.lean)
that intervening window calls restore its descriptor before the next grant.
For separate fields of a typed row, the reader reconstructs the common
array projections and any subscripts captured before an intervening edit.
In Lean, `Surface.Frame.Sibling.Row.leaf?` replaces `leaf`. A cut stores
its indexed row here. An uncut packed field uses `none` and reads its
own last subscript. For a worker, the [reader](../Vive/Compiler/Correspondence/Framed/Script.lean)
keeps each projected descriptor live from its opening until the argument
is ready. [`WorkerProjection.Valid`](../Vive/Compiler/Correspondence/Framed/Publications.lean)
relates that slot to the field selected by the operand.
The [window tests](../tests/integration/source_forms/logical_calls/windows.py)
also check permissions and separation when the windows span both workers.

In `test_reuse_workers_after_a_conditional_split`, the helper reads one
window while splitting the other. On success two joins use a child
and the other half in opposite orders. Once the children leave scope, or
if the helper refuses, the last join can edit the original halves. To keep the
separation proof across a call, `workerSeparation` checks that every
position receiving a retained window preserves its descriptor.
This uses the [scheduler's input and publication checks](../Vive/Core/Reference/Interleaving/HostLoans.lean)
on both exits. Workers can still change the bytes inside their writable windows.

The schedule check follows each reachable pair of instructions through calls,
forks and all four join outcomes. It compares the grant cuts, bank layout,
retained slots and launch conditions. At the same ticks with the same inputs
and run options, a proved entry has matching live workers, saved calls, grants,
memory and release records. Hosted runs require corresponding launch decisions
and provider replies, including waits. The [built-in runner](../Vive/Compiler/Correspondence/Scheduling/Execute.lean)
agrees at every fuel budget. The comparison erases PCs and fault location text.

Run `./vive coverage surface/spec/examples/tasks.vive norm3` to check both
child observations. `sourceTaskObservations` recovers the local tickets from
each lexical parent and finds them in the selected graph. A [local function
that launches its own child](../../surface/tests/concurrency/scopes/nested.vive)
has a separate ticket, even when both parents use the same name.
For each ticket, the retained parent identifies the target and argument
slots of the call before its empty pack. On every ordinary returning
Reference path, each successful reply for that ticket precedes one pack
and one unpack, in that order. The sequence can repeat in a loop.
A skipped scope issues no ticket.

With the declared caller frame width, the [nested call proof](../Vive/Compiler/Correspondence/Framed/TaskDuty/Dispatch.lean)
traces a ticket's nonempty result list back to one worker. The worker
declares these slots vacant at entry and live only on success. Inside each
dispatcher, preparing the next call from the entry frame gives the same
inputs and saved window parents as the observed call.

In the [partition example](../../surface/tests/concurrency/scopes/partition.vive),
all three children call `paint`. Each ticket follows its own result position
through the dispatchers. Restoring the input windows leaves those positions
intact. Reading a result slot after the reply, pack or unpack gives the same
value or vacancy error. A ticket without results still requires one
consumption. Memory behind a descriptor can change.

The call path and output positions identify the worker. Independent checks
of the written captures, denial causes, faults and termination are outside
this claim. The separate schedule checks compare the selected graph with
the graph from replaying the source.
For the earlier braced syntax,
see the [draft 491 window and result proofs](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/design/checked-declarations.md#check-proof-coverage).

An inserted jump can cost a worker a tick and make `sourceSchedule` fail.
`sourceInterleaving` checks whether repeating or omitting that tick gives
the same visible execution. Each action keeps its tick number, the path
from the root to its worker, and the entire tree and world after the step.
All provider polls, joins and failed visits remain visible. An infinite
schedule of live visits exists on one graph exactly when it exists on the
other. A [total correctness proof](../Vive/Compiler/Correspondence/Scheduling/Total.lean)
requires every visit to succeed and every schedule to reach a permitted
terminal outcome. This proof transfers in both directions for any
postcondition on the outcome, held grants, banks, world and provider state.

When a callable entry dispatches to the scheduler, each successful result
has a [source execution](../Vive/Compiler/Correspondence/Scheduling/Execute.lean)
with the same returned values, refusal or fault and the same final memory. If
the callable entry passes admission and its source contract holds for every
schedule, the selected call returns a permitted result at every sufficient
fuel budget.

For example, `./dev coverage core/std/tests/sync/tasks.vive grouped` reports
`proved` for both `sourceSchedule` and `sourceInterleaving`. During
specialization an ordinary step keeps its continuation on the same row,
even when it must skip the next block. [`ordinary_width`](../../proofs/lean/ViveProofs/Diagnostics/Clone/Instruction.lean)
proves that each reified instruction without a structural key occupies
one row. The scheduling check compares the actual worker actions and edges.

For [`grouped`](../std/tests/sync/tasks.vive) and the
[checksum client](../bench/concurrency/destinations/group.vive),
`libraryProtocols` lists the provider assumptions and reports `conditional`.
Both readers use [unsigned comparison bounds](../Vive/Core/IR/Comparison/Proof.lean)
to check the cancellation flag and worker count. At dispatch the group requests
the smaller of the queue length and the supplied worker limit. A worker
can split its request only when its count exceeds one.
For the checksum client, the [task reader](../Vive/Core/Reference/Library/TaskGroup/Repeated/Paths.lean)
checks a captured limit and increasing index or a decreasing count. It derives
the scalar update and Reference step bound from the selected loop.
In `grouped`, after a successful group each input request appears exactly
once at its original index across the remaining queue and the tagged results.

The [module test](../tests/integration/tooling/inspection.py) packages
the same example as `client.grouped`. Its protocol report includes
`tasks.task_group` among the client's targets and checks that
specialization through launch and recovery. For collection calls,
`librarySemantics` uses the member name and selected type arguments
to propose a model. It checks both exits of the entire caller. A map
merge uses the handler selected by that particular merge call.

Try `./vive coverage examples/durable-kv/service main` for the
[key-value server](../../examples/durable-kv/service/server.vive).
`libraryProtocols` lists qualified methods such as `sync.cancel_check`.
The member name selects a protocol to check. The reader checks the body
and provider calls of that specific method. `renderedAtomics` and
`renderedSharedCells` check the emitted workers under the listed provider
assumptions.

### What survives execution?

| Query field | What to inspect |
| --- | --- |
| `librarySemantics` | What result and instruction bound does the reader prove for this selected library operation? See the [operation models](../Vive/Core/Reference/Library/) and [word map and set example](../std/map.md#check-a-word-operation). |
| `referenceFrame` | Live and suspended slots, nested storage, exact loan roots, and release records through calls and faults. A [chunk descriptor](../std/slice_chunk_rows.vive) is anchored to its input. Borrowing its inline `shape` field borrows the descriptor itself. |
| `scheduledOwnership`, `hostedExecution` | Ownership and storage in all workers and their parked callers after any successful finite sequence of scheduler steps. A hosted run includes resources held outside the task tree. |
| [`octetLoans`](../Vive/Compiler/Coverage/Octets.lean) | For an immutable grant, the descriptor retains exactly the live source’s selected bytes. Issuance leaves the region store unchanged and accepted byte windows stay backed across changes to that store. For a materialized loan, Reference encodes the selected elements in a fresh region. A shared return preserves the lender. An exclusive return decodes the live region at the issued layout. An octet buffer recovers its original capacity and length with the edited bytes. Retirement preserves all other occupied regions. [Issuance and return proofs](../Vive/Core/Reference/OctetLifetime.lean) |
| `byteOrigins` | Where does each borrowed byte range come from at a read, a call or a return? [This example](../tests/integration/place_values/values.vive) passes a suffix of a local `bytes[]` table to a helper. For a returned window into typed storage, this proof bounds the interval in an immutable image and checks that the declaration names a shared input. The loan checker tracks the actual lender. External results keep their original interval guarantees. The [report](../Vive/Compiler/Coverage/ByteOrigin.lean) lists any assumptions about external replies. |
| `byteAuthority` | Backing of original storage and confinement of writes to the mutable entry ranges, including typed views. A serial proof can also cover explicit faults. Look for [replay and exchange](../../proofs/lean/ViveProofs/Concurrency/Locality.lean) for ordinary serial calls. |
| `workerSeparation` | At most one active worker can write an original byte. Given exclusive writable inputs, the proof follows stable input descriptors, grants before dispatch and [whole loans, disjoint fields and split results](../Vive/Core/Reference/Interleaving/FieldSource.lean). For windows returned by a helper, it checks the byte ranges at their respective element widths on every successful exit. [Examples](../tests/integration/object_views/README.md#borrow-two-writable-regions) |
| `hostedFrame`, `providerABI` | Required output shapes, callbacks and input preservation at provider calls. |
| `destinationOwnership`, `destinationWorker` | Ownership while results are pending and the single-use reservation protocol. Check the stated prerequisites for each arena and ticket. |
| `libraryProtocols` | For listed source-library instances, the [request sequence](../Vive/Core/Reference/Library/Dialogue/Visible.lean) and public values match the compiled body under its callback contracts. The [two-read client](../Vive/Core/Reference/Library/ReadJobs/Provider.lean) joins each issued handle and restores the host inventory under the worker contract. The [construction wrapper](../Vive/Core/Reference/Library/Construction.lean) forwards the publisher's result or disposes of the returned draft. The [cancellation proof](../Vive/Core/Reference/Library/Cancellation/Provider.lean) accounts for cloned tokens and checks their response after a request under the atomic provider contract. The [shared edit wrapper](../Vive/Core/Reference/Library/SharedEdit.lean) unlocks with the modified payload on both callback exits. Each instance lists its selected targets. |
| `protocolExecution` | For graphs with grants, protocol instructions, or joined work, every successful [Reference scheduler path](../Vive/Core/Reference/Interleaving/Authority/Path.lean) preserves the grants held by active tasks and saved callers. Replaying the selected protocol instructions with their actual inputs yields the same FIFO, publication, and transaction stores. |
| `protocolProgress` | From fresh grants, every state reached by a successful Reference or hosted prefix has a selector tick that avoids an internal FIFO or publication wait. One full selector period covers every choice at that state. The [analysis](../Vive/Core/Reference/Interleaving/Waiting/Certificate.lean) checks the assembled graph and the actual nested calls and joins. When `sufficientTicks` is present, the [completion proof](../Vive/Core/Reference/Interleaving/Waiting/Network/Completion.lean) establishes a declared return by that scheduler budget from typed inputs. Provider responses depend on the environment. |
| [`workerService`](../Vive/Compiler/Coverage/WorkerService.lean) | For a live worker tree of depth $d$, does the stock scheduler take a non-waiting turn within $2^d$ ticks? A conditional verdict lists the provider assumptions. A refutation identifies the stranded workers. The reader infers payload origins for [channel senders](../bench/concurrency/typed-wire/delegate_receiver.vive). Without a sender it checks the modeled interactions directly, so an unsupported verdict can identify an unknown handle or wait mode. |
| [`serviceExecution`](../Vive/Compiler/Coverage/Service.lean) | For a service `main`, do the linked and prepared graphs give the same public Reference report or diagnostic for every launch? |
| [`serviceWrapper`](../Vive/Compiler/Service/Wrapper/Verify.lean) | Does the emitted `main` call the worker and report its result with `VIVE_OBSERVE` enabled or disabled? |
| [`serviceWorker`](../Vive/Compiler/Coverage/Service/Worker.lean) | Does the parsed C service reproduce the Reference outcome? Check which targets, schedules and creation outcomes the proof covers. |
| `protocolRetirement` | With fresh grants at `main`, both exits checked and the fault classification verified, every reported stop retires the grants. A transaction or publication excludes explicit faults. The [custody proof](../../proofs/lean/ViveProofs/Protocols/Reference/Custody.lean) accounts for one live transaction owner or one receipt across parked callers and workers. The [request grammar](../Vive/Protocol/Completion.lean) requires reconciliation after an uncertain attempt and before a retry. When delivery succeeds but the acknowledgment is lost, the remaining operations are reconciliation and settlement as applied, interspersed with cancellation polls. This assumes definitive reconciliation. |
| `workerSafety`, `isolation` | The [verdicts](../Vive/Compiler/Coverage/Policies.lean) decide whether every procedure reachable from a concrete root by calls or callbacks satisfies its [effect policy](../std/sync.md). When the report includes [`Selection.ordinary`](../Vive/Core/Reference/Provider/Calls/Check.lean), every completed provider-backed Reference execution of that body returns by the success or error exit. This gives no termination guarantee. The query analyzes the selected bodies in a module that also registers other methods. [Storage restrictions](../Vive/Core/CallEffects/Storage/Resolve.lean) follow nested type arguments and record fields to their provider. A [refuted static policy](../../proofs/lean/ViveProofs/Diagnostics/Policies.lean) carries the policy name and a path in `firstUnsupported.path`. Each hop records a feasible call PC or a declared callback. The final diagnostic identifies the offending worker, its source name, location and reason. An instruction issue includes its PC and source words. |
| `progress`, `projectedProgress` | Whether any reachable state can consist entirely of disabled waits and unfinished joins. [Opt in](../std/sync.md#check-for-deadlock) with `deadlock_free`, or inspect a concrete entry using `--waits`. Unknown waits can prevent certification. |

If `byteAuthority` lists `Locality.replay`, fix the input slots and
run policy. Equal bytes throughout the input byte views, including
editable views, give the same serial Reference success or refusal,
returned slots and final editable bytes. For example, if the second
increment in [`twice`](../../surface/tests/libraries/byte-module-dag/diamond/source.vive)
refuses, the first edit remains visible. With `Locality.exchange`,
two completed calls can change order when neither can write a byte
in the other's readable ranges. Both results and the final memory
stay the same. This covers ordinary returns in the closed interpreter.
Read the separate claims for faults, callbacks and concurrent schedules.

For a [service entry](../examples/service.vive), read **`targetProfiles`**
and **`launchProfiles`** separately. The [target reader](../Vive/Compiler/Service/Worker/Targets.lean)
checks the caller and workers under 18 combinations of observation,
optimization and word helpers. If only the observed portable target
is proved, `targetProfiles` is 1, `targetFailure` explains the gap
and only the label schedule is reported. In [banks.vive](../tests/integration/linked_calls/banks.vive),
one helper disposes its private rows even without observation because
they can hold saved words. The [worker reader](../Vive/C/Service/Body/Parser/Forwarding.lean)
checks the array and count on that call in all 18 targets.
The little-endian LP64 model assumes successful configuration and IEEE
preflight. The C compiler, runtime helpers and OS are trusted.

For a [guarded service byte read](../Vive/C/Service/Body/Parser/Bytes.lean),
the guard and load must use the same view and index under C operator
precedence. For example, `(i & mask) < src.len` guards `src.data[i & mask]`.

The [octet search example](../spec/examples/utf8-octet-search.vive) uses
`slice.find_byte` and `slice.rfind_byte`. For each lookup the service
reaches, the [embedded worker reader](../Vive/C/Views/Search/Parser.lean)
matches the call directly to a worker in the emitted C translation
unit. It applies the same scope rules as an exported byte view. The
[search result](../../proofs/lean/ViveProofs/Renderer/Views/Search.lean)
requires both optimization profiles to agree on the status and result
slot and leave the input bytes unchanged.

In `serviceWorker`, `launchProfiles` counts representatives of the
observed portable label execution. `faultProfiles` counts terminal
faults (exit 2). `pendingProfiles` counts representatives still live after the
[100,000-tick stock budget](../Vive/Compiler/Service/Launch.lean).
A pending worker may be spinning. Use `--waits` to inspect deadlock.
Across [C targets](../Vive/Compiler/Service/Worker/Targets.lean),
the reader reuses a parsed worker only with the same observation mode,
selected declarations and worker text. It checks the caller under each target.

Run `./vive coverage surface/spec/examples/reserved-fill.vive main` for a
[buffer of C records](../../surface/spec/examples/reserved-fill.vive).
Services and managed exports use the same worker reader. It reads the
typedef from each [guarded declaration](../Vive/C/Objects/Headers.lean),
matches the guard to the declared shape and checks that the layout
assertions name the declared fields in order. The C compiler enforces
the asserted sizes, alignments and offsets. Scalar locals retain their
declared integer widths and signedness. A worker can combine typed
storage and scalar helpers, as in the
[checked product with named rows](../spec/examples/static-named-rows.vive).

Try `./vive coverage core/bench/utf8-ascii/pair.vive main` from the repository root.
The [example](../bench/utf8-ascii/pair.vive) builds UTF-8 text and compares
windows of the same owner. The worker checks integer conversions at the
declared C width and reads each requested octet through the borrowed
descriptor. For a local `bytes` initialized from a literal, the reader
follows copies of the descriptor’s address and length.
An out-of-range guarded load takes the refusal branch. An
inaccessible address inside the window leaves the proof unsupported.
The allocation-failure profile faults and the ordinary profile returns.

The [projected owner example](../spec/examples/projected-owned-value.vive)
branches on a lookup result. On the modeled LP64 target, a byte tag
precedes a union of tuples of 64-bit unsigned words. Each arm starts at
offset 8 and the longest arm determines the size. The projected fields
`f0` and `f2` in this example occupy the same word.

The [Reference order checker](../../proofs/lean/ViveProofs/Concurrency/Communication/Service/Options.lean)
and the parsed worker share [launch domains](../Vive/Compiler/Service/Scope.lean).
Each representative covers launches with the same [answers along that path](../Vive/Compiler/Service/Step.lean).
A cancellation poll reads `--cancel`, submission reads `--undelivered`
and `--lost-ack`, and FIFO send and receive read `--channel-io-error`.
Reconciliation and close need no new host input. All workers share
one allocation flag and at most one `--deny BANK EPOCH` key.
With `--allocation-fails`, changing the key creates no extra profiles.
When a launch can observe bank identities, a helper
[reserves an identity for each local](../Vive/Core/Native/WorkerBody.lean).
A helper that needs banks only to [pass its arguments to another worker](../tests/integration/linked_calls/banked-denial.vive)
can forward the caller’s bank array. As with an unbanked helper,
the [reader](../Vive/C/Service/Body/Calls.lean) advances the sequence
without creating local rows. A later allocation sees the same denial key.
A fork arm with a reserved range keeps its physical rows.
The [service tests](../../proofs/lean/checks/ServiceOrders.lean) rule out
a FIFO race that would require two distinct denials after a successful allocation.

**`workerSchedule`** describes whole-label turns. **`effectSchedule`**
allows a switch at child activation, each prefix operation and the final
transfer. Each reports the [common guarantee](../Vive/Compiler/Service/Worker/Guarantees.lean)
across the proved targets with successful pthread creation.

| Value | What the schedule establishes |
| --- | --- |
| `stock` | The result agrees on the stock sequence of selectors (0, 1, 2, …). |
| `any-selector` | Every selector gives the same result at the checked budget. |
| `recurrent` | Every recurrent selector eventually reproduces each terminating source outcome. |
| `all-orders` | Every finite return agrees with the source. If the source terminates, recurrent selection reaches its outcome and `promptTurns` or `effectPromptTurns` bounds prompt selection. If the source is pending, no order returns and recurrent selection reaches a stationary blocked state. |

A [recurrent selector](../Vive/C/Service/Body/Scheduling/Fairness.lean)
revisits every lane at every depth. A prompt selector visits each lane
within $2^d$ turns at depth $d$.
At each join, [one bit](../Vive/C/Service/Body/Scheduling/Selectors.lean)
chooses a child. If a sibling has finished or execution is serial, both
bit values can select the same side. The reader checks that side once.

**`observedPthreadCreation`** and **`ordinaryPthreadCreation`** report
[startup coverage](../Vive/Compiler/Service/Worker/Creation.lean) in each
mode. `assumed` requires successful creation. `solo` covers every selector
and creation sequence. Under `independent`, every completed order
agrees with the stock source even when each attempt can succeed or fail. `admission` equates the possible completed reports with those
of the two stock source admission policies. Both `independent` and
`admission` identify exit 70 with a refused mandatory creation.
The [creation check](../Vive/C/Service/Body/Scheduling/Creation.lean)
can ignore this choice on effect turns that only bind a queued child's
inputs and bank reservation. A label turn can also execute its first fork.

The [schedule checks](../Vive/Compiler/Service/Worker/Orders.lean)
reuse the verified caller. All targets share a [decision tree](../Vive/Compiler/Service/Answers.lean)
of source outcomes. The [ordinary process status](../Vive/Compiler/Service/Worker/Status.lean)
is 0 on success or 1 on ordinary refusal.
Each [frontier node](../Vive/C/Service/Body/Scheduling/Choices.lean)
supplies the same turns to [sibling and publication checks](../Vive/C/Service/Body/Scheduling/Shield.lean)
and [history monitors](../Vive/C/Service/Body/Scheduling/Edges.lean).
The [order and history checks](../Vive/Compiler/Service/Worker/Schedules/Verify.lean)
resume independently with the same results and budgets as fresh searches.
Look for `pthreadLifetime`, `channelHistory` and `transactionHistory`
to see which histories were proved. A live [pthread lease](../Vive/C/Service/Body/Scheduling/Threads/Owners.lean)
retains the lifetime IDs of borrowed cells. Nested ownership follows the
enclosing parallel right arm and cannot cycle.

The [Reference](../Vive/Compiler/Service/Trace.lean) and [parsed C](../Vive/Compiler/Service/Worker/Stationary.lean)
readers can finish a pending profile early if all turns preserve the
complete state. The [C prefix reader](../Vive/Compiler/Service/Worker/Trace.lean)
also skips whole periods when the state recurs and every selector chooses
the same effect at each step. It executes the remaining ticks. In the [all-order search](../Vive/Compiler/Service/Worker/Schedules/Options.lean),
a productive layer containing every state from an earlier nonempty
layer [rules out a finite bound](../Vive/C/Service/Body/Scheduling/Checker.lean).
These comparisons include the heap. A self-jump still counts as a
non-waiting turn.

To check **which shared input supplies a returned window**, run the
[Lean example](../../proofs/lean/checks/SharedResult.lean) after `make proof`.
It selects a record field on one branch and a stored row on the other.

```sh
cd proofs/lean
lake env lean checks/SharedResult.lean
```

For your own file, use `Vive.Source.load` and `ViveProofs.Surface.certify`
to obtain the selected graph. Pass the graph, its worker and the zero-based
result slot to [`ViveProofs.Surface.SharedResult.check`](../../proofs/lean/ViveProofs/Surface/SharedResult.lean).
On success, `.down` proves `Returns`. For every successful Reference exit
from a frame of the declared size, `Trail` identifies the named input by slot
and follows the fields, cell indices and ranges read on the executed path.
`Issued` links the resulting interval to the exact value retained on that
path. Two inputs may contain identical bytes.

This optional reader follows one chain at a time within a worker. It can
decline a valid program that passes the result through another worker or
combines several live chains. It gives no termination or native address
guarantee. The ordinary `byteOrigins` query is unchanged.

These proofs require a valid starting state. Live owners have distinct
identities, held capacity covers the live storage and writable input
ranges are exclusive. Incoming references in an anchored record must
belong to the stated input. A fault in the entry task after a join
disposes of the remaining frames and ends the schedule. Foreign code must honor its declarations. A
proof that each step preserves an invariant does not promise that the
next step will succeed, that a scheduler is fair or that the program
terminates.

Some queries establish stronger or more specific results.

- `parallelExecution` proves that every modeled step can run and
  preserves worker ownership and backing. `dispatchEntry` checks
  setup through the first launch. `interleaving` records all five
  outcomes at each site. Both checks use [the same rules](../Vive/Core/Reference/Interleaving/DataSlots.lean)
  for scalar data, whole slots, lengths, sequence reads and field projections.
  A [worker certificate](../Vive/Core/Reference/Interleaving/Worker.lean)
  keeps its formal input row with a proof that the row equals `inputs p q`.
  Every launch checks its own captures and write permissions.
  A caller or its helper can lend byte literals to workers. In
  [worker-tail-readers](../spec/examples/worker-tail-readers.vive),
  `main` shares a literal’s suffix through `pair`. In
  [`sharedLiteral`](../examples/check-interleaving.lean), the helper
  gives the same literal to both workers while one writes to a
  separate destination. The proof assumes that the literal regions
  used by the checked bodies are backed and disjoint from writable inputs.
  Each literal retains its pool position and grants only read access.
  A literal first introduced inside a worker needs a separate proof.
  When a worker constructs a variant with plain data, the proof follows
  the word tag and payload fields. In the [record example](../../surface/tests/concurrency/scopes/records.vive),
  both workers return saved variants and the parent matches them.
  If every case carries plain data, a worker can match a variant by
  value or through a shared reference. The input must have a declared
  tag and the corresponding field types. In the [parallel match
  example](../tests/integration/source_forms/logical_calls/windows.py),
  one worker consumes a copy of `Mark`. The other borrows the original
  and reads `mark.tag` and the selected point’s weight. A case that
  does not match leaves the slots unchanged. Transferring an owner
  in a variant needs a separate proof.
  A worker can narrow an editable record window to a field, then use
  that field as packed bytes. Each projection stays within the original
  write grant. In [the packed field example](../tests/integration/source_forms/logical_calls/windows.py),
  a worker writes a 24-bit big-endian value into a seven-byte field
  and leaves the trailing byte alone. If the value exceeds 24 bits,
  the store refuses and its sibling can still write. If the initial
  split fails, neither worker starts.
  The frame, entry and worker proofs share
  [word operations](../Vive/Core/Reference/Primitive/Words.lean) and
  [strided byte windows](../Vive/Core/RowWindows.lean). In
  [`test_workers_on_strided_rows`](../tests/integration/source_forms/logical_calls/windows.py),
  each worker counts trailing zeros in a mask and looks up the row
  index in a table. A negative pitch visits rows in reverse. For
  positive width, every row must fit even when selecting the first.
  At zero width, only the row index must be in range. An invalid
  index can refuse in one worker while its sibling still writes.
  Workers can also compare byte windows, integer views or integer slices with
  `==`. In
  [`test_workers_compare_both_halves`](../tests/integration/source_forms/logical_calls/windows.py),
  the caller compares both inputs. Each worker then compares its
  corresponding half, including when a half is empty.
  In [`indexed_pair`](../std/tests/sync/results.vive), the caller reads
  a 16-bit little-endian index at byte offset `pos` and selects a
  record from `rows`. Either lookup can refuse before launch. Each
  worker then reads the word in `xs` selected by its field of the
  record. In `joined_steps`, a checked addition can refuse before
  launch or inside a worker. A refused addition leaves its frame
  unchanged. In `paint_jobs` and `snapshot_point`, the
  worker proof follows scalar records through moves, copies, field reads
  and unpacking. In the [nested record examples](../tests/integration/source_forms/logical_calls/windows.py),
  the first caller reads one record and lends the copy to both workers.
  Each `step` adds the copied `stamp.tick` to its own row’s `stamp.tick`.
  Updating the original row leaves the shared copy unchanged.
  An invalid snapshot index prevents launch. The second caller unpacks
  and repacks a record. Each `swap` exchanges `event.left` and
  `event.right`, increments a wrapping 16-bit field, and writes the
  saved left member through an editable typed view.
  In `adjust`, each worker converts the shared `f32` to `u16` before
  updating its own row’s float and Boolean. If the conversion refuses,
  that worker writes nothing. The worker and frame proofs use the same
  operand and result types for Boolean and floating-point arithmetic,
  comparisons, conversions and bit operations. A
  [host supplying a scalar](../Vive/Core/Reference/Provider/Worker.lean)
  must use the indicated precision for a floating-point result.
  In `update`, the caller shares a copy of a row containing two
  stamps. Each worker reads the second copied stamp and updates a
  selected stamp in its own row. An out-of-range index refuses in
  that worker. The other worker can still publish its edit.
  The worker proof follows fixed-array literals, repeated elements,
  lengths, read loans and exchanges, including arrays of records.
  A plain input record needs its declared member count and the
  interpreter’s value types at every leaf. An array needs its declared
  length. Reading a typed view establishes these facts for the copy.
  The dispatch proof tracks them across edits, calls and repacking.
  It does not require a C layout for ordinary records passed by value.
  For a shared reference or slice with opaque members, the entry
  assumptions cover the declared projections. In
  [`genericKeys`](../examples/check-interleaving.lean), the caller
  reads a word from `&Row<T>` and a worker looks up a key in
  `slice<Row<T>>`. Each row needs a word at the key position.
  The proof establishes no type for `item:T` and gives no right to
  move it.
  An opaque value can cross a fork intact. It must be present and
  cannot be a bare byte descriptor. In
  [`keepJobs`](../examples/check-interleaving.lean), the worker opens
  a single-field product and repacks its original `T`. Its peer
  keeps a distinct value of that same unknown type. Neither has
  the facts needed to inspect the payload. On a declaration graph,
  `dispatchEntry` follows the named bodies. For example, the
  [`visit` declaration](../bench/static-methods/duties.vive) forks.
  Its `Ticket` binding selects `local_visit`, which returns directly.
  In [`settle`](../std/tests/sync/closures.vive), a closure
  consumes a mobile `Job` with one word field. The source checker enforces
  its move-only use. Both closure exits carry only scalars. When a worker
  transfers the payload into another resource, as in `outcomes`, the proof
  follows the original value through unpacking and repacking. Each captured
  storage owner or loan has a unique holder. For a scalar, plain record,
  variant with plain cases or fixed array, the worker also needs the
  payload’s declared shape and value types. `dispatchEntry` checks
  that the caller supplies them. In
  the [mobile record example](../tests/integration/source_forms/logical_calls/windows.py),
  `choose` reads `job.score.code`, unpacks `score`, saves a copy and
  returns the original record to `job`. Reading the fallback from the
  copy leaves `job` intact. Replacing the payload falls outside this
  exact transfer proof.
  In [`joined_vector`](../bench/concurrency/joined-scalar-views/vector.vive),
  the worker proof follows the word selected by a key comparison.
  `dispatchEntry` requires the reference memory to stay unchanged
  during preparation, so it excludes this initial allocation. Opening
  packed windows on an inline array can also require
  [`lend elements`](../Vive/Core/Reference/Loans.lean), which creates a
  fresh reference region. An incoming byte view already has backing.
  In `snapshot_point`, `dispatchEntry` follows a copy
  for the first worker and a helper that edits the original while
  preparing the second worker. In `split_heads`, it follows the checks
  on two word spans and the end of the first loan if the second fails.
  In `two_terms`, it checks the packed cell count and each subrange
  of the incoming typed slice. Each selected element retains its type.
  The same [rules](../Vive/Core/Reference/Interleaving/DataSlots.lean)
  follow read-only ranges before launch and inside a worker. In
  [`test_workers_narrow_read_only_ranges`](../tests/integration/source_forms/logical_calls/windows.py)
  one worker slices an input again and calls a reader. For an
  element borrowed from that subrange, the proof identifies the
  [resident and the unique holder of the input](../Vive/Core/Reference/Interleaving/Transfers.lean).
  The other worker reads a word span and a local fixed array. The
  proof shows that each element of that array is a word. An out-of-range
  cut or index can refuse without changing the inputs.
  The entry check uses each helper or worker’s access to its arguments.
  [Two workers](../tests/integration/source_forms/logical_calls/windows.py)
  can read a mutable input and its suffix even when one of them writes
  to a separate output.
  In `four_words`, each worker lends its span to two nested readers.
  Both readers retain the original input, and only one descriptor
  carries the obligation to return it.
  In `split_marks`, `distribute` and `paint_jobs`, a helper prepares two
  byte windows from one mutable input. The proof records which input
  ranges contain each window and checks that the workers receive disjoint
  pieces. The caller keeps its complete descriptor while they run.
  In the [three-way partition](../../surface/tests/concurrency/scopes/partition.vive),
  the caller checks and grants each child window before entering the
  dispatcher. If a range fails, the parent refuses before any worker
  starts. The scope’s `else` handles a denial at launch. The
  [entry proof](../Vive/Core/Reference/Interleaving/Entry.lean) covers
  this preflight and the first dispatch.
  In `weighted_pair`, both workers read the same packed bytes and
  `view<word>`. The proof protects every byte of each word, including
  when another worker can write to a disjoint range.
  In [`shift_entries`](../tests/integration/object_views/access.vive),
  `dispatchEntry` follows the conversion from bytes to padded records
  and the preparation of two mutable typed windows. The
  [worker proof](../Vive/Core/Reference/Interleaving/ObjectCells.lean)
  follows each decoded record and confines a store to the worker’s
  byte range. An invalid field or index can refuse a read without
  changing the frame. The other worker can still write. In
  `swap_pairs`, the caller selects an inline array before launch.
  Each worker reads and rebuilds a record using its scalar fields.
  `renderedObjects` reads the thread declaration before finding the
  array projection at its label in the caller’s emitted C function.
  In `fork_fields` and `relay_fields`, both captures borrow from
  one typed view. The [field proof](../Vive/Core/Reference/Interleaving/Columns.lean)
  compares byte intervals within a row and allows the row indices
  to differ. A typed cut advances by whole rows. If a field contains
  more rows, the proof follows each cut and projection inside it.
  This covers a direct launch and a launch in a helper.
  In `save_history`, a worker projects an inline field itself.
  The schedule proof confines the write to that field inside
  the worker’s original window.
  `scheduledReturn` tracks caller obligations through the join.
  These individual readers can decline a program
  covered by the more general ownership proof.
- `scheduler` covers the [common protocol machine](../Vive/Language.lean)
  and its library laws. An integer or Boolean stored as a Reference word
  fits a word slot. For example, the [signed minimum](../../surface/tests/numeric/signed/source.vive)
  projects to a word containing the high bit. The reader evaluates integer
  operations on two literals and preserves the bits of full-width copies.
  It declines slots stored as octets. This projection checks the slot kind.
  The `typing` result covers the declared scalar type.
  With no scratch rows, the scheduler omits `set` and binary word
  operations that write a local. It checks both edges of a comparison
  reading a local. For each successful Reference step,
  [`localWord_step`](../../proofs/lean/ViveProofs/Protocols.lean)
  proves the visible slots and memory are unchanged and a projected
  turn can follow the same edge. Another turn can take the opposite
  edge and eventually return a different value. The scheduler checks
  safety for all such turns. It still declines a local word written
  back to the argument bank.
  A plain variant slot carries a tag and scalar payloads stored as
  Reference words. The scheduler checks arm arity. `typing` checks the
  nominal declaration. Try
  `./vive coverage surface/tests/results/forwarded.vive constant_error`.
  The [callee](../../surface/tests/results/returned.vive) returns
  `Err(20)` on the successful procedure edge. In this projection,
  calls with scratch slots must pass the whole argument frame.
  Each return leaves the scratch slots vacant. If this projection
  fails, the scheduler also tries omitting local words used only
  in tests and writes to the same slot. It keeps variant payloads
  and every local used to write another slot. With no such locals,
  the argument bank alone suffices for a prefix call or a fork.
  The [variant step proof](../../proofs/lean/ViveProofs/Protocols/Variants.lean)
  compares construction, copying and consuming case tests with Reference.
  Each admitted step takes the same edge, produces the same values and
  preserves the heap.
  In [`calculate`](../tests/integration/tooling/middle.vive), the
  increment uses the whole frame and cannot refuse. Both call exits
  lead directly to a successful return. When their live slots differ,
  the reader projects a tail call and checks the caller’s exit rows.
  `dequeRead` proves which element an admitted
  indexed or front read returns, including refusal.
- The [journal proof](../tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement)
  uses the replies to a particular invocation. Acknowledgement requires
  writes covering the original packet followed by sync on the same file.

### Which parts of the emitted C does the reader check?

A worker can have a proof even when its public export requires a host
grant. Try the [foreign call](../bench/scalar-inputs/foreign.vive).

```sh
./vive coverage core/bench/scalar-inputs/foreign.vive foreign_inputs
```

In `exports[0].proofs`, `renderedWorker.status` is `proved` under
the listed assumptions about the provider. `renderedExport.status` is
`unsupported` because the default request lacks a grant for the module
declaring `vive_probe_words`. `grantedExport.status` is `conditional`.
Read `grantedExport.requiredGrants` to see which module the host would
have to trust. The coverage query leaves that decision to the host.
For either granted report, a plain path in `requiredGrants` takes
`--trust-foreign-module FILE`. Use `--trust-asm-module FILE` for
`asm:FILE` and `--trust-region-module FILE` for `region:FILE`.
A single file can require more than one kind of grant.

Lean readers can call `Coverage.publicReports` in
`Vive.Compiler.Coverage.Granted` for both `grantedExport` and
`grantedViews`. Pass the selected `Products` as the last argument.
Both readers inspect the same preview for that request and report
their conclusions separately.

A direct external word declaration also emits a private C adapter. Try
`./vive coverage benchmarks/cases/stdlib/slices/std_slice_common/clock.vive slice_elapsed`.
`renderedWorker` checks how the adapter passes inputs to the named
`providerSymbols` entry and which results it publishes on each exit.
The [adapter proof](../../proofs/lean/ViveProofs/Renderer/Hosted/Adapter.lean)
uses the supplied response. The external declaration, implementation,
linkage and normal return remain trusted.

The fields depend on the selected entry. An absent field has no verdict.

| Query field | Question answered |
| --- | --- |
| `renderedObjects` | For each reachable object operation, does the C statement at its PC label give the Reference outcome once control reaches that block? If typed windows occur as call arguments and there are no separate object operations, the reader checks the window guards and argument expressions. Issuing and retiring storage loans are separate instructions outside this statement profile. Check `renderedWorker` for the complete worker. [Object views](../tests/integration/object_views/README.md) |
| `renderedWorker` | Does the emitted worker agree with Reference? Read the [worker report](../Vive/Compiler/Coverage/Rendered.lean) for the supported control flow, results and assumptions. |
| `renderedExport` | Does the [public C entry](../Vive/Compiler/Coverage/Public.lean) check its inputs, call the worker and publish the specified outputs? |
| `grantedExport`, `grantedViews` | Can the reader justify the public export or byte-view wrapper if the host trusts every listed module? [Authority proof](../../proofs/lean/ViveProofs/Exports/Authority.lean) |
| `renderedViews` | Does the emitted public C function agree with the selected worker on status, result words and in-place edits of byte views or word pointers? The reader checks Boolean literals, typed integer comparisons and explicit widening back to a word. Nested workers can receive a Boolean by value or through its address. Both C profiles cover [`byte_difference_bounds` and `byte_unequal_bounds`](../std/byte_difference.vive). In a counted loop the reader can check a full-width cached expression against the current operation even if the fallback narrows the operands. Facts carried across a loop opening or latch must refer to declared objects outside the private loop cells. It follows nested calls, whole operands, call windows and [local byte loans](../../proofs/lean/ViveProofs/Renderer/Views/Loans/Window.lean). A whole loan copies the descriptor. For a read-only literal, both the address and length must come from the same parent. A local window can only grant writes inside its parent’s writable range. For a guarded [series of rows](../Vive/Core/RowWindows.lean), the reader checks that the member test, footprint and pointer use the same layout and index. A zero-width row keeps the parent pointer. Linking the footprint test requires the supplied range and word-product helpers. A speed profile that hoists the test can remain unsupported. A failed host preflight preserves all caller bytes. Worker refusal retains preceding edits and leaves result pointers untouched. In a returned structure, a declared refusal sets `refused`, publishes the designated words and zeroes omitted members. Preflight rejection returns a zeroed structure. A proved `sourceProgram` identifies the workers in the corresponding source interpretation. `established` records a preflight proof when the worker comparison has a gap. For a speed-dependent body, `profiles.sizeOrUnoptimized` and `profiles.speed` report the two macro settings when either validates. Both must validate for a complete claim across profiles. The worker proof follows loop copies and checks that every transfer into a body with omitted bounds establishes its required extents. It covers counted and tiled visits and fused product stores. [Worker proof](../../proofs/lean/ViveProofs/Renderer/Views.lean), [target selection](../../proofs/lean/ViveProofs/Renderer/Views/ABI/Profile.lean), [Public call](../../proofs/lean/ViveProofs/Renderer/Views/ABI.lean) |
| `renderedHost` | Does the complete default C export for immutable host records, typed slices or text agree with `runHostObserved`? Checks the public record declarations, range and alias guards, worker bodies, omitted bounds checks and ordered result stores. If removing a check leaves its failure block without a label, the reader still parses the block and verifies the live access. Both preprocessor profiles are checked for versioned loops, including their affine indices and guard failure paths. The private-owner proof checks initialization, forwarded loads and release order, with matching allocator decisions on reached requests. The host comparison covers status and success words. A direct comparison preserves the instruction budget. An optimized comparison preserves finite replies. For a mapped body returning fresh words in physical order by value, [`Bodies.declared_refusal`](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies.lean) separately relates `refused` and its fields to that worker’s Core refusal slots. Unselected members are zero. A rejected preflight returns a zero struct with `refused` clear. The caller supplies initialized storage matching the nested `HostInput` values and a checked runtime header. `ViveProofs.ABI.Mapped.Host.certifyFiles` accepts an application mapping for `--c-host`. [Reader](../Vive/Compiler/Rendered/Host.lean), [host input and reply proof](../../proofs/lean/ViveProofs/ABI/Mapped/Host.lean), [optimizer link](../../proofs/lean/ViveProofs/ABI/Mapped/Host/Optimization.lean), [linked header](../../proofs/lean/ViveProofs/ABI/Mapped/Host/Runtime.lean), [versioned loops](../../proofs/lean/ViveProofs/ABI/Mapped/Host/Profile.lean), [private owners](../../proofs/lean/ViveProofs/ABI/Mapped/Owners/Link.lean) |
| `renderedDestruction` | Does every named destructor selected by the default C export release its represented owners in reverse field or live index order? The reader covers nested records, tagged and pointer-encoded unions, boxed cells, arrays, buffers, compaction cursors and sparse stores with occupancy bytes. It proves the backing contents at each free, including untouched holes, and the exact receipt and capacity changes. For certified recursive stores it recovers the caller, allocation, index and continuation label from the threaded descriptor, including the encoded pointer and ticket of a boxed cell. For a [nested variant](../tests/integration/objects/nested_drop.vive), the reader checks each enclosing tag or null-pointer test on the path to a child. The [declaration reader](../Vive/C/Resources/Fragments.lean) checks private record, variant and array guards against the typedef and recognizes adjacent guarded application records. For an [inline array prefix](../bench/slice-edit/exception.vive), the represented elements end at the descriptor’s length, bounded by the declared array capacity. Following a chain of typedefs back to one declaration lets a nested field and its destructor use different C names. Each alias must occur in the emitted text. See [`release_batch`](../tests/integration/tooling/edits.vive) for an array of owned buffers. Each helper has a source type, C type, symbol and zero-based declaration section and ordinal. An incomplete report identifies the first unresolved helper. [Selection](../Vive/Compiler/Rendered/Resources.lean), [release and declaration proofs](../../proofs/lean/ViveProofs/ABI/Resources/Public.lean), [recursive walker](../../proofs/lean/ViveProofs/ABI/Resources/Threaded/Public.lean) |
| `renderedRelease` | Does every managed drop reached in a selected lowered worker call its typed destructor on the intended slot and jump to the success PC? The reader checks the entire labeled C statement, its receiver declaration and callee in all 18 service profiles, including workers with a bank table. The [worker reader](../Vive/C/WorkerSource.lean) follows labels inside generated `for (;;)` loops when it recognizes each statement start at that level. If a declaration there could shadow the receiver, the loop contributes no labels. Each visible label must be unique. A proof of impossible incoming edges discharges a missing statement. For example, initializing a buffer or sparse store at literal capacity zero cannot refuse. The one-step theorem pairs the resulting ledger with the Reference release for any represented live receiver. Counts include all CFG-selected sites. [Site inventory](../Vive/Core/Native/Resources/Sites/Source.lean), [issued worker](../../proofs/lean/ViveProofs/ABI/Resources/Sites/Public.lean), [step](../../proofs/lean/ViveProofs/ABI/Resources/Sites/Step.lean) |
| `renderedCallbacks`, `renderedCallbackClient` | Does the synchronous [adapter](../Vive/Compiler/Coverage/RenderedCallbacks.lean) preserve arguments, edits and faults? The client report checks the selected handler and caller separately. |
| `renderedAtomics`, `renderedSharedCells` | Do the listed methods implement the modeled operations on atomic handles and shared cells? [Runtime assumptions](../Vive/Compiler/Coverage/RenderedSync.lean) |
| `renderedHandshake`, `renderedTaskPair`, `renderedMutexEdit` | Do the [cancellation handshake](../std/tests/sync/stop.vive), [task pair](../std/tests/sync/tasks.vive) or [mutex edit](../std/tests/sync/lock.vive) have the same observable outcomes in the source and C models? Read the scheduler and allocation assumptions for each claim. |
| `nativeCancellation` | Does the C entry disable pthread cancellation through acquisition, the worker call, cleanup and publication? The [restoration proof](../../proofs/lean/ViveProofs/Protocols/Native.lean) assumes the runtime implements these operations and that workers, callbacks and cleanup preserve the mask. |

For an entry with byte views, the
[view reader](../Vive/Compiler/Coverage/Views.lean) can supply a missing
`renderedExport` verdict from the same public definition and worker.
The [linked call proof](../../proofs/lean/ViveProofs/Renderer/Views/ABI/Linked.lean)
assumes the runtime header and its active macros pass the reader for
the caller’s byte order. It relates the completed Reference call to
the linked entry’s status, result publication and final bytes.
For [`byte_copy`](../std/byte_copy.vive), the
[configured call proof](../../proofs/lean/ViveProofs/Renderer/Views/ABI/Profile.lean)
covers both speed settings. Passing preflight alone or only one
setting leaves the public verdict to the other readers.

In this [shared-slice call](../tests/integration/source_forms/logical_calls/windows.py),
`pick` can return a reference into either input. Both borrow from the
same argument to `wrap`. The [frame check](../Vive/Core/Reference/FrameOccupancy/Composition/Frames.lean)
follows both paths so `sourceOwnership` can prove the declared origin on return.

For a [wide physical header](../tests/integration/source_forms/logical_calls/declarations.py),
`referenceFrame` uses the live names on each exit to determine the
expected slot states. `renderedWorker` checks parameters and local
declarations in emitted order. The public adapter has its own proof profile.

A worker can compare a window to a byte literal and then read `data[i]`.
The [worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Literals.lean)
uses the literal bytes recovered from C, including zeros. Each descriptor
keeps its declared position even when uninitialized locals occur between
literals. For a guarded read, `renderedWorker` checks the descriptor,
index and refusal label. An omitted guard needs a proof that the index
is in range.

Run `./vive coverage std.ascii_digits ascii_hex_suffix` for a worker that
looks up digits in a literal and writes them from right to left.
`renderedWorker` checks both outputs of `divmod` and proves that the store
index and byte value fit when C omits those tests. A short destination
keeps the digits already written before refusal. For example, four bytes
hold `cdef` after a refused write of `0xabcdef`.

For `edit i:word`, the caller lends the worker a writable
`uint64_t *`. Run `./vive coverage std.bit_writer bits_write` or
`./vive coverage std.bit_writer bits_write_unary`. Both have a private
`renderedWorker` check and a public `renderedViews` check. They share
[one proof of the body](../../proofs/lean/ViveProofs/Renderer/Views/Artifact.lean).
For both writers, the linked entry also has a `renderedExport` verdict.
Try `./vive coverage std.ascii_prefix ascii_prefix` for an edited
input whose two speed profiles must pass independently.

If the worker check stops after the reader validates the public entry,
`renderedViews.established` records the [pointer preflight
proof](../../proofs/lean/ViveProofs/Renderer/Views/Edits.lean).
It covers the alignment of edited word pointers, separation of writable
ranges and preservation of caller memory when admission fails. The full
`renderedViews` verdict remains unsupported.

Both worker readers follow [long sequences of word edits](../tests/integration/source_forms/logical_calls/declarations.py)
in label order. In the view reader, a `continue` targets the
[innermost C loop](../../proofs/lean/ViveProofs/Renderer/Views/Forever.lean).
Closing its scope restores the outer loop’s target.

The [public word edit check](../../proofs/lean/ViveProofs/Renderer/Views/Edits.lean)
covers pointer entries with words and optional byte views.
`ABI.Edits.linked_source_iff` selects the active header and worker
before capturing the caller’s words. It compares the status, final
bytes and words published on each exit with the Reference call.
`counts.editedWords` counts input pointers separately from staged
`resultWords`. In `./vive coverage std.bit_reader bits_unary_continue`,
two inputs (`pos` and `zeros`) are edited and one result (`ready`) is staged.
Preflight checks each edit's eight-byte alignment
and separates every writable span and word from the other ranges.
If a check fails, no caller bytes change. Once the worker runs, both
success and refusal keep preceding edits. Only success publishes
the staged results. The sequential model compares the initial and
final contents of each live word in native byte order.

For an all-word entry with edited inputs, `renderedExport` and
`renderedViews` report the same public call. Try
`./vive coverage core/tests/fixtures/media/planar_color.vive sws_yuv_matrix`.
The wrapper loads `kind` through its checked pointer and passes its value.
The [proof](../../proofs/lean/ViveProofs/Renderer/Views/Captured.lean)
checks that the slot and every forwarded operand keep their values
along the selected Core execution. The worker proof relates the C
result to that observation. `Effect.captured` identifies the same
value in caller storage on either exit. A [packed byte store](../../proofs/lean/checks/ViewC.lean)
can change the buffer while retaining its captured offset and value.

In `./vive coverage core/tests/integration/source_forms/logical_calls.vive exchange`,
the results are two taken words. The wrapper saves their values, calls the
worker and publishes inputs 1 and 0 on success. `counts.returnedInputs` counts
these results. `Effect.transferred` follows the original declaration's success
order. Overlapping result ranges refuse before the call.

The scalar, numeric and typed-object readers under `renderedExport`
require value inputs for scalars. The [export check](../../proofs/lean/checks/Exports.lean)
rejects an address of a private copy in place of an edited input,
including when the optimizer candidate omits the binding.

The [C reader](../Vive/C/Objects/Bulk/Reader.lean) checks both speed
settings. For a fitted copy it checks that the worker recovers the last
element from the destination and any borrowed pointer from the source.
Every slot and byte then matches the checked loop, so execution can
continue even if the next operation refuses. The
[copy example](../../proofs/lean/checks/ViewC.lean) copies from a slice,
then attempts one more write. It rejects a changed index or pointer.

A fill repeats the same literal or input through the available range.
The [input proof](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Uniform.lean)
covers a direct store, an aggregate copy and scalar casts to the input's
own C type. The [loop proof](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Fill.lean)
shows that all cells and bytes match when the workers resume, even on a
short destination. For example,
[`pad_and_terminate`](../tests/integration/object_views/access.vive)
writes spaces and, if there is room, a final zero byte. On refusal its
handler returns the reached cursor.

For a [mixed integer and IEEE export](../tests/integration/integers/precisions.vive),
try `./vive coverage core/tests/integration/integers/precisions.vive temperature32`.
When `renderedExport` is proved for a single scalar result, the
[wrapper proof](../../proofs/lean/ViveProofs/Exports/Floating/Source.lean)
relates the public C result to the selected source. It uses the declared
width and signedness of each integer object. In this example the
three guards test the two interval bounds and IEEE controls. A failed
[interval check](../../proofs/lean/ViveProofs/Exports/Floating/Preflight.lean)
leaves the caller's storage unchanged. The destination must be writable
and have the declared C type. Read the listed assumptions about the
numerical primitives, runtime and C toolchain.

In the same example, [`FromInteger.public_iff`](../../proofs/lean/ViveProofs/Exports/Floating/FromInteger.lean)
gives the numerical result. Every in-range temperature reaches the
wrapper as that exact integer and rounds once to binary32, to the
nearest value with ties to even. The reader recognizes direct and
generic conversions to either IEEE precision, including entries
that return the raw result bits.
Converting via `f64` first can change the answer for a wide integer.
That two-step expression does not receive the single-rounding theorem.

For a word containing integer bits, try
`./vive coverage core/std/int_float.vive i64_to_f64`.
[`FromInteger.encoded_iff`](../../proofs/lean/ViveProofs/Exports/Floating/FromInteger.lean)
describes the integer that the source selects before rounding. For
example, `f32(i16.from_bits(raw))` reads the low 16 bits as a signed
integer, so `0x1234ffff` gives −1.

For `x + f32(7 / 2)`, the [mixed worker proof](../../proofs/lean/ViveProofs/Renderer/Floating/Flow/Step.lean)
follows the folded word quotient of 3. If both integer outputs go
unused, the proof still checks refusal when the divisor can be zero.
For word and fixed-width `/` and `%` with a literal zero divisor,
it checks the jump to refusal even when C omits the success label.
[Division example](../../proofs/lean/checks/Numeric.lean)

For the reverse conversion, try
`./vive coverage core/tests/integration/ieee_bits/float_int_issuer.vive f64_as_Count`.
When `renderedExport` lists [`truncated_iff`](../../proofs/lean/ViveProofs/Exports/Floating/Exact.lean),
the modeled entry accepts exactly the finite inputs whose integer
part fits the destination. Here 7.75 returns 7 and 0.75 refuses
because the interval starts at 1. Refusal leaves caller storage unchanged.

For checked scalar arithmetic, try
`./vive coverage surface/tests/numeric/full-word/candidate.vive add`.
On overflow the [worker](../../surface/tests/numeric/full-word/candidate.vive)
faults. `renderedWorker` checks the negative C status. `renderedExport`
also checks that the public wrapper returns false and leaves the result
untouched. For a bounded parameter, try
`./vive coverage surface/tests/build/call-planning/source.vive zero_after`.
The wrapper checks the declared integer interval before the worker runs.
The [interval proof](../../proofs/lean/ViveProofs/Renderer/Objects/Public.lean)
interprets each input in its C carrier, including the sign bit. A failed
check returns false without publishing a result.

For [`eager_and`](../../surface/tests/numeric/bitwise/candidate.vive),
the division by zero faults before the bitwise operation. The reader
checks the emitted jump to the fault path. If a scalar statement or
return has lost its label, the
[reachability proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Access.lean)
must rule out every incoming edge.

The [scalar worker proof](../../proofs/lean/ViveProofs/Renderer/Workers/Integer.lean)
also covers a cast with no refusal label if the destination accepts
the entire source representation. A [generic cast](../../proofs/lean/checks/Exports.lean)
from `word` to `u64` meets this condition. Casting the same input to
`range<0,42,u64>` still requires a range check.

For a Boolean result, try
`./vive coverage core/tests/integration/compatibility/1.0/parity.vive even`.
The [worker](../tests/integration/compatibility/1.0/parity.vive)
stages a C `bool`. The public result pointer designates a `uint64_t`.
[`Behavior.boolean`](../../proofs/lean/ViveProofs/Exports/Floating/Invoke.lean)
gives the stored value on success, either zero or one.

For a [typed result](../../proofs/lean/checks/ViewC.lean) from a byte
worker, the [wrapper reader](../Vive/C/Views/Public/Snapshots.lean)
checks the destination’s declared snapshot type, its full `sizeof`
range and the ready byte. The [proof](../../proofs/lean/ViveProofs/Renderer/Views/Snapshots.lean)
observes the variant tag and active fields in declaration order.
A nested record may use a local typedef of the same declaration.
A separate record with identical fields is a different type.
For a nested projection such as `tree.left.right`, the reader checks
each C member's position in order from the original slot.
For an admitted caller with valid operands, `Snapshots.source_iff`
proves that a given C status, result cell and byte heap are possible
exactly when a completed worker run and its publication match them.
Success sets the ready byte to one. Refusal preserves the old
result even if the worker changed input bytes. The proof assumes
the issued C type’s size and alignment and makes no claim about
padding. If only the wrapper is understood, coverage reports the
admission and rejection proofs under `established`.

The [object wrapper](../Vive/C/Objects/Public/Parser.lean) applies the
same rule at each Boolean position. The [mixed tuple](../../proofs/lean/checks/ViewC.lean)
returns a `word`, a `bool` and an `i16` from a function on `view<bool>`.
The three destinations have types `uint64_t *`, `uint64_t *` and `int16_t *`.

A byte wrapper can test a bounded scalar before or after the address
checks. Both tests use only argument values and refuse without writing.
The reader preserves scalar test order and [checks](../Vive/C/Objects/Public/Admission.lean)
the complete list against the declared bounds.

Try `./vive coverage surface/tests/libraries/utf8/modules/client.vive valid`
for a byte-view predicate. The [view reader](../Vive/Core/Native/ViewC/Public.lean)
checks input intervals and matches each private result stage to the
worker parameter. The [call proof](../../proofs/lean/ViveProofs/Renderer/Views/ABI.lean)
covers named integer domains with unsigned 64-bit storage. Rejection
preserves the result even when the index is inside the view. Success
publishes word and Boolean results as unsigned 64-bit words in target byte order.

For `valid`, both `sourceProgram` and `renderedViews` report `proved`.
For a closed execution, which receives no provider replies,
[`retained_closed`](../../proofs/lean/ViveProofs/Exports/Hosted/Observation.lean)
equates the selected worker’s completed observations with those of
the retained program. These include the exit and declared slots or
the occurrence of a fault, together with final memory. For that same
root and a proved C profile, substitute this equivalence in
[`ABI.source_iff`](../../proofs/lean/ViveProofs/Renderer/Views/ABI.lean)
or in [both directions of the snapshot proof](../../proofs/lean/ViveProofs/Renderer/Views/Snapshots.lean).
The issued wrapper determines which result words or active fields
reach the caller. Both sets of assumptions apply. Check
`sourceProgram.workers` for any selected Core or generated definitions.
If `sourceProgram` is unsupported, the C comparison only establishes
agreement with the selected Reference graph.

In a byte worker, the [integer reader](../Vive/Core/Native/ScalarC/Checked.lean)
matches the operand casts, tests, refusal edge and final store against
the Core operation at its declared width and signedness. For example,
`u8(value)` refuses a word above 255. If you interpret the byte as
an `i8` with `i8.from_bits`, checked addition refuses a sum below
−128 or above 127. In the [left shift](../../proofs/lean/checks/ViewC.lean),
a refused shift leaves the earlier byte edit visible and the result
unchanged. A successful shift publishes the bitwise result. Changing
the shift bound or overflow operation prevents certification. For a
guarded cast into a narrower interval such as `range<0,1>`, the
reader checks the source against the bounds before conversion and
matches the destination’s physical width. For a comparison that produces
a Boolean, both operand casts must match the declared width and signedness.
For example, `i8.from_bits(src[index]) < 0` succeeds with true for a
byte of value 255. An unsigned operand cast changes that answer and
prevents certification.

When a byte worker copies or moves a typed word, the reader checks its
declaration and both C slots. A move can take a nominal integer with
unsigned 64-bit storage. The reader accepts Boolean XOR when the
[stored word analysis](../Vive/Core/StoredWord/Transfer.lean)
shows that both input flags are zero or one. Literal flags,
integer comparisons into a word and other XOR results supply
these bounds.

When a wrapper takes one view and returns at least three unsigned
words, it can test consecutive destinations in ascending or descending
address order as one range. Otherwise it tests the ranges individually.
For a typed input, both paths must check the same element count, width
and alignment. The [signed view example](../../proofs/lean/checks/ViewC.lean)
returns the index, a Boolean and the length. Its check rejects altered
offsets, widths and separation tests.

For a [packed map](../bench/byte-map/continuation.vive), try
`./vive coverage core/bench/byte-map/continuation.vive fallible_pair`.
This mapper reads little-endian pairs, refuses the marker `0x1234` and
writes each preceding pair in big-endian order. Once the input contains
whole pairs, its byte length is exactly the space the output needs.
A six-byte input fits a seven-byte destination and leaves its last byte
untouched. A five-byte destination is too short, so no pair is written.
For maps that change the element width, the check compares whole
element counts. The
[map proof](../../proofs/lean/ViveProofs/Renderer/Views/Mapping/Replay.lean)
replays the C loop one whole element at a time. It covers the helper
call, value check, byte order and refusal. An in-place map such as
`pub map advance inplace u16be step` can use this proof with one
writable descriptor for both reads and writes. If the helper preserves
each word, for example by XOR with a captured zero, the C loop can
skip the stores. The proof checks that both views use the same
descriptor and layout. It also covers
[identity copies](../bench/byte-copy/copy.vive) when the source and
destination ranges are disjoint.

When an object worker copies a number, the
[assignment proof](../../proofs/lean/ViveProofs/Renderer/Objects/Step.lean)
checks that both slots have the same C representation. A copy leaves
the source live. A move vacates it in Reference. For example, a
[generic callee](../tests/integration/object_views/proofs.py) borrows
an array and returns a `u8`. The caller adds at that width,
so 255 wraps to zero before widening to `word`.

Try `./vive coverage core/tests/integration/tooling/forward.vive sampled_float`.
The caller lends the original float and flips the sign of a private copy.
Both bit patterns [fit in 32 bits](../Vive/Core/StoredWord/Transfer/Proof.lean).
Their XOR returns `0x80000000`.
The [object worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Singles.lean)
also checks [imports from raw words](../tests/integration/object_views/proofs.py).
`f32.from_bits(n)` refuses before writing if `n` exceeds `0xffffffff`.
An in-range literal needs no branch.
Every word fits `f64.from_bits(n)`. Sign reversal preserves all other
bits, including a NaN’s payload.

For an [indexed record update](../tests/integration/object_views/access.vive),
try `./vive coverage core/tests/integration/object_views/access.vive cut_store`.
The C worker jumps past a word overflow test because the increment
starts from a 16-bit value. The [branch proof](../../proofs/lean/ViveProofs/Renderer/Words/Step.lean)
gives that destination on every visit. The [object worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Access.lean)
rules out all incoming edges to the omitted refusal label. The packed
write still checks that the sum fits in the field.
The same proof excludes refusal of a checked integer conversion when
the destination interval covers the full source representation. For
example, [`word(v)` on a borrowed `u16`](../tests/integration/source_forms/logical_calls/scalars.py)
can lose its refusal label after specialization.

The [`sum_halves` worker](../tests/integration/object_views/proofs.py)
reads two bytes and refuses if either is missing. The second byte cannot
reach 256, so the early return loses its assignment label. The [worker reader](../Vive/Core/Native/ObjectC/Group/Image.lean)
checks that no incoming edge can reach it. Calls and faults keep their
labels for callee lookup and unwinding. The worker halves the first
byte in a 32-bit slot, then widens that result to add half of `n`.
The [word expression proof](../../proofs/lean/ViveProofs/Renderer/Objects/Step.lean)
checks the shift and conversion. It uses the bound at the next
instruction to show that the intermediate result fits its C slot.

Run the same command with `byte_windows` to check two writes through
byte views. A nonempty subview receives 19 in its last byte. After
releasing it, the worker writes 5 to the first byte of the whole view
if one exists. The [C reader](../Vive/Core/Native/ObjectC/Group/Singles.lean)
checks the index and the stored value separately. For each omitted test,
the [worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Access.lean)
uses the incoming views or facts at the store to establish the required
bound. A byte read also fits a 32-bit or 64-bit C word slot.

Use `raw.Triples.len` to count complete 24-bit fields. In the
[prefix example](../tests/integration/source_forms/logical_calls/packed.py),
`raw.Triples[..].len` reads the same count directly from the named byte view.
For `raw.Triples[..n].len`, it opens the checked cut before reusing the
word `n` as the field count. A fixed byte array can use the same prefix
rule. Selecting `.bytes.len` on that cut measures the clipped byte
extent, three times the field count. The checked scaling bounds `n`
even when the field count needs no division. The [word pass](../Vive/Core/StoredWordPlan.lean)
uses that bound and the byte range of `raw[0]` to prove their sum fits.

The [packed length reader](../Vive/Compiler/Correspondence/Framed/Operands.lean)
counts complete scalar fields. It keeps the byte count for one-byte fields and
checks an unsigned shift for widths 2, 4 and 8. For 3 and 6, Core
divides by the width and reuses the temporary byte count for the
remainder. The [24-bit example](../tests/integration/object_views/proofs.py)
counts two complete values in an eight-byte row. It has `sourceFramed`,
`renderedWorker` and `renderedExport`. The [packed key proofs](../Vive/Core/Reference/Library/PackedKey/Packet.lean)
use the same count of full eight-byte words for construction, hashing
and comparison. [Construction](../Vive/Core/Reference/Library/PackedKey/From/Read.lean)
fills a fresh owner, then packs it with the length. The Reference bound for `packed_from` is
`47 + 7 * (count / 8)` steps, with integer division. The
[shared store](../std/tests/sync/store.vive) keeps its `retainedLocators`
claim under the provider assumptions listed in its report.

For [division of an indexed word](../tests/integration/object_views/proofs.py),
Core produces both a quotient and a remainder. Surface reuses one
private word at the end of the frame for the unused result of each
word `/` or `%`. The source reader checks which result each expression
keeps. C can omit the private word. The
[worker proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Division.lean)
checks both operands, zero handling, the arithmetic width and each emitted
write. A discarded word has no C address. The
[location proof](../Vive/Core/Native/ObjectC/Partition/State.lean)
still locates each retained value in a declared C cell or in the member
bytes of an inline object. A later borrow writes only its destination, so
a condition such as `x % 2 != 0` can choose between two loans. The
coverage report identifies the discarded word exception.

In `values[i] % n +% values[i] / m`, C checks the first array index
and omits the second comparison. The reader verifies the array,
element size, index and destination of both accesses. To accept the
missing comparison, the [element proof](../Vive/Core/Optimize/ElementCheckProof.lean)
shows from the earlier successful lookup that this access succeeds
on every path to it. When `values` borrows the array, C can also omit
the label that would end that loan on refusal. The
[predecessor check](../Vive/Core/Native/ObjectC/Group/Packed.lean)
uses the same index decision and rules out every other incoming edge
before it accepts a missing label.

`advance_stamp` edits a `word` field in an indexed record. The C worker
adds the delta and compares the sum with the original field. Overflow
refuses before the store. The [member proof](../../proofs/lean/ViveProofs/Renderer/Objects/Member.lean)
checks the emitted expression and both jumps against the selected
operations. It can read or update one in-place scalar member per
instruction.

Try `./vive coverage core/tests/integration/object_providers/provider.vive revise`.
Here the call itself selects the typed window. `renderedObjects` checks the
[labeled call](../Vive/Core/Native/ObjectC/Group/Placing.lean), including
its refusal edge. The [projection proof](../../proofs/lean/ViveProofs/Renderer/Objects/Group/Passing.lean)
matches the argument position, first element, count and stride to Reference.
An empty temporary descriptor keeps its parent address. At the
[foreign boundary](../tests/integration/object_providers/README.md),
the adapter passes null for that empty range. `providerABI` remains conditional.

For a whole slice of an inline array such as `row.payload.items`,
`renderedObjects` follows the [declared member types](../Vive/C/Objects/Tables.lean)
through private C records and checks the array’s declared extent.
The record typedef supplies the type of each named field. Byte offsets
for object projections still require C layout assertions.
For a mutable window, generated C addresses the inline array from
the start of its enclosing object. The C compiler supplies the
field offset with `offsetof`. This keeps suffix edits visible to
the caller under GCC’s interprocedural optimization.
[Whole-field example](../tests/integration/source_forms/logical_calls/windows.py)

An interface call can have the same window proof. Try
`./vive coverage core/tests/integration/packages/queue/lib.vive forward_rows`.
The proof assumes that the frame’s readable descriptors and integer
operands match Reference. Parents must be live, and indices and counts
initialized. The proof leaves the interface’s state and callback code opaque.

In [`prefixes`](../tests/integration/place_values/values.vive),
the C worker declares a fixed array of byte views. The
[object reader](../Vive/C/Objects/Worker.lean) keeps its length as
part of the local type so it can locate and certify the reachable
object statements for `renderedObjects`.

With `lookup_pair`, the [C reader](../Vive/C/Objects/Locals/Parser.lean)
follows the element stores that build a nested fixed array. The
[construction proof](../Vive/Core/Native/ObjectC/Locals/Assembly.lean)
uses their declared strides. This example has `renderedWorker` and
`renderedExport`. It has no typed object instructions to report under
`renderedObjects`.

For a constant element borrow such as [`values[1]`](../tests/integration/object_views/proofs.py)
from a two-element array, Core emits the address without a bounds test.
The [worker reader](../Vive/Core/Native/ObjectC/Locals/Rule.lean)
checks the literal against the declared extent and matches the index
and element type to the C address. If the refusal label disappears,
the proof checks each incoming edge and uses the typed row length
to rule out refusal at the borrow.

In the [static order example](../spec/examples/static-order-policy.vive),
`main` takes no inputs. It calls two scans that allocate buffers and
check the order of their elements. The managed reader checks the worker
and public entry even without a typed object statement.

Try `./vive coverage core/tests/integration/tooling/vector.vive filled_pair`.
Each [SDK fill](../tests/integration/tooling/vector.vive) constructs a
buffer through an output pointer. The first seed selects zero-initialized
storage. The second is a negative 16-bit integer. `renderedWorker` and
`renderedExport` check three allocation paths. Either request can fail,
or both can succeed. The reader compares each request with Reference,
including elements already held, and checks that refusal preserves the
caller's result.

For sparse stores the model uses byte occupancy, as with the
runtime's default metadata under a `VV_REALLOC` hook.
The [recursive node example](../spec/examples/recursive-stored-record.vive)
starts with an empty sparse store. Its generated `VV_ZERO(vv_slots)`
initializes null pointers and zero counts without an allocation attempt.
Both reports follow the recursive finalizer and check success and refusal
of the one request for backing storage. In a grouped export the reader
links each call to the finalizer with the same complete C name.
The [array edit](../tests/integration/linked_calls/private-edit.vive)
applies `VV_ZERO` to the type of its fixed array of words.
The model follows nested members, initializes the first union arm and
leaves padding unspecified.

An index can also select a [record in an array literal](../tests/integration/object_views/proofs.py)
stored in a buffer. The [managed worker reader](../Vive/Compiler/Rendered/ObjectStorage/Indexed.lean)
uses the lengths of constructed arrays to split the `word` input.
For a three-element row it checks indices 0, 1 and 2 separately
and proves the refusal for all larger indices together.
The proof includes allocation failure, record copies and the end of each loan.

Try the same command with `window_method`. Core unpacks the packet
into field slots. The C worker keeps the fields in place, increments
the ID and copies the tags. The [member proof](../../proofs/lean/ViveProofs/Renderer/Objects/Member.lean)
checks the increment and the conversion of the updated ID to `word` at
the declared field offset. Overflow preserves the original bytes. The
[array proof](../Vive/Core/Native/ObjectC/Partition/Transfer.lean)
matches the tag copy and indexed read to the separate Core slot. The
element pointer is backed by the packet. A bad index leaves the earlier
ID write visible.

`renderedObjects`, the callback reports and the synchronization reports
can include a `stage` field. `export` means the public C translation
unit. `lowering` means worker code rendered before public export.
C compilation and the host implementation remain trusted.

### What does the native plan preserve?

`optimizedGraph` compares the linked Core input to the graph prepared
for native emission. With the same inputs, policy and provider, every
completed serial Reference run has a corresponding run in the other
graph with the same status, public argument slots, memory and provider
state. This includes memory after a fault unwinds the caller stack. The
[source theorem](../../proofs/lean/ViveProofs/Optimization/Graph.lean)
extends the result through validated source expansion.

A packed operation can specialize a worker for known integer inputs.
For a signed byte `x` of −7, `lane.reduce_add(x.bits,8)` sums 249 and
seven bytes of 255. The checker verifies the
[inputs at each reached call](../Vive/Compiler/Optimization/Arguments.lean)
and the [folded result](../Vive/Compiler/Optimization/Words.lean).

For scheduled collection runs, `selectedExecution` can use the
[bank reader](../Vive/Compiler/Optimization/Banks/Plan.lean).
An allocation size can become a constant if both operands read the
same word. The destination, denial decision and both successors must
agree. Copying a range preserves the bank identities and saved words.
Opening a whole window such as `window := src[..]` preserves them too.
The reader can certify folding `save window first` followed by
`restore n window ?` to an assignment of `first`.
Moving between two empty stacks leaves both empty. Try
`./dev coverage core/bench/collections/vector.vive main` or the
[map example](../bench/collections/map.vive).

The [scheduled projection](../Vive/Compiler/Optimization/Scheduled/Support.lean)
can also follow retained inputs through calls. In the
[bank example](../tests/integration/linked_calls/banks.vive), `save_word`
preserves `right` at 30, so `selectedExecution` can certify folding
the final addition to 31. The typed schedule supplies the callees'
frames, including each provider's published inputs.

The [validator](../Vive/Compiler/Optimization.lean) first aligns
reachable actions. For [substitutions and constant folding](../Vive/Compiler/Optimization/Words.lean),
it relates registers holding the same value at the reached source instruction.
The [analysis](../Vive/Compiler/Optimization/WordFlow.lean) records
equalities established by successful comparisons, copies and folded
arithmetic. A projection from a whole borrowed slot can record its base
register as the source. The analysis tracks the original register when
folding a copy or an arithmetic identity, so that its value can remain
equal across a loop even when individual iterations carry different
literals. A fact at a join must follow from every incoming edge.
It survives a call when its registers retain their values on the
selected exit. The operand shapes justify removing a read, and the
folded operation produces the same next instruction and memory.

In the [provider example](../tests/integration/linked_calls/provider-reads.vive),
`required` copies the reply from `poll` and adds one. The optimizer
removes the copy. Both graphs must still read the reply to complete,
so the comparison needs no assumption about its type. The
[read check](../Vive/Compiler/Optimization/Demand.lean) also covers
a removed borrow when the prepared graph must read the same place
before it changes. In `transferred`, the reply supplies a byte offset.
The load reads that offset before checking the extent. If it succeeds,
the store reads both the offset and the word before it can refuse an
out-of-bounds destination.
In `identity`, adding zero becomes a copy that
still reads the same register. In `optional`, the selected arm can skip the
reply. Its comparison still depends on a correctly typed reply.

The [B-tree iterator](../std/btree.vive) borrows `tree.links` to
measure the path storage before moving the map. Each step borrows
the iterator to read `entries.len` before editing its chosen path.
Both graphs project the same fields.
The serial comparison for [`append_word_map`](../bench/btree-order/append_cost.vive)
therefore covers the full drain without requiring typed replies from
the foreign timing hooks.

In the [word buffer example](../bench/optimizer/reach-memory/effects.vive),
a successful read proves that a later store has room. Its refusal would
have reached a channel. The host can call the worker once that path
is ruled out. The [word access proof](../Vive/Compiler/Optimization/WordGuards.lean)
rechecks the bound in the worker whose history the validator follows.
It establishes that the primitive cannot refuse at that site, even
without a contract for the values returned by a callee.
Check `selectedExecution.scheduleOptions` when the prepared graph no
longer needs the scheduler. In [this allocating worker](../bench/optimizer/reach-memory/bounds-only.vive),
the comparison with serial execution uses the default scheduler options.

When both arms of a [conditional branch](../Vive/Compiler/Optimization/Convergence.lean)
reach the same label, the reader follows each arm through the original
instructions. Every discarded operation, including a
[read through a shared word loan](../tests/integration/tooling/inspection.py),
must be safe to skip in the projection at that label. The proof retains
the finite source steps, so one target jump corresponds to the original
branch and its chosen arm.

If the optimizer replaces a [predicate and its branch](../Vive/Compiler/Optimization/Fusion.lean)
with a jump, the reader proves that the original test takes that edge.
The omitted predicate value must be safe to forget at the destination.
See the specialized capacity checks in the [bucket lookup](../std/tests/collections/buckets.vive).

After a foreign call, a substitution may depend on a word passed by value.
In that case the claim lists the input positions in `providerFacts`. A
reply must keep those values on both ordinary returns. The
[retention proof](../Vive/Compiler/Optimization/Retention.lean) establishes
this premise for the word ABI's staged reply and follows the original
values through subsequent calls, including recursive ones.

For an [inlined access](../Vive/Compiler/Optimization/Inlined.lean),
the proof follows the resolved helper through its ordinary steps to
the return instruction. The mapped access preserves the same value,
refusal, caller arguments and memory. The proof checks every helper
in a forwarding chain and follows [private copies](../Vive/Compiler/Optimization/Staging.lean)
that stage the index or the loaded value.

[Load forwarding](../Vive/Compiler/Optimization/Cells.lean) remembers
the index and value of each successful word access alongside
[proved word equalities](../Vive/Compiler/Optimization/WordFlow.lean).
If a store writes a computed constant, the checker can reuse that value
after the register changes, as long as the owner and index still refer
to the same cell. Reloading a word into its own register preserves
equalities with earlier copies. In
[`stored_member`](../tests/integration/checked_optimizer/accesses.vive),
`u16le` names a field of type `owner`. The reader traces the borrowed
field back to the owner. The mask uses the updated word at that index.
Try `./vive coverage core/tests/integration/checked_optimizer/accesses.vive stored_member`.

The target can retain a refusal block that the source can never enter.
The [graph check](../Vive/Compiler/Optimization/Reader.lean) can omit
an instruction pairing there only when a validated source table excludes
that site. If inference fails, every target-reachable site still needs
a pairing. See the [store and reload examples](../tests/integration/checked_optimizer/accesses.vive).

[Borrow projections](../Vive/Compiler/Optimization/Borrows.lean) use
the original place and field path while both the loan and its base
retain their values. When a local copy or projected field is borrowed,
the checker can prove a borrow of the original place yields the same
Reference value. See [`adjacent` and `delegated`](../tests/integration/checked_optimizer/snapshots.vive).
At a join such as [`checked_limit`](../tests/integration/place_values/values.vive),
the selected loan protects every possible backing place. When an
intermediate shared reference or immutable slice ends, [Core traces the surviving
lenders](../Vive/Core/Loans/Rebase.lean).
[Reference typing](../Vive/Core/Reference/Typing/Loans/Links.lean)
proves that the retained links still describe projections of the
original storage. Removing a borrow requires a
readable path in the source frame, and ending a reference releases no owner.

For private inline arrays, the [serial graph reader](../Vive/Compiler/Optimization/ScalarArray.lean)
can check that a scalar slot holds the value of a particular array cell.
It follows literal-index exchanges, loans and projections, keeping an
equality at a join only if it holds on every incoming path. A cell
can keep its initial value or reuse a previously copied value. When a
loop updates a cell, a visible copy can justify a later read of the
private slot. Across a call, the checker retains these equalities only
for slots the caller does not pass. Omitted writes must leave fault
cleanup unchanged.
Try `./dev coverage core/tests/integration/typed_lanes/maps.vive paired_taps`.

The [call check](../Vive/Compiler/Optimization/Dispatch.lean) compares the
values of window bounds before either graph moves its arguments. A proposed
return bit must hold at every reached return site before it can rule
out a continuation. Window preflight can still refuse, and the provider
can still select either ordinary exit.

The prepared [worker choices](../Vive/Compiler/Optimization/Lowering.lean)
identify the source procedure and constants used to specialize its body.
[Each call site](../Vive/Compiler/Optimization/Arguments.lean) must supply
the chosen values at the indicated argument positions. The execution proof
carries them through parked callers, including recursive activations.

[The frame relation](../Vive/Compiler/Optimization/Differences.lean)
tracks slots after an assignment disappears. Both their previous and
new values must be safe to forget during fault cleanup. Another write
can make a position visible again. A checked load does so on success
and keeps the old value on refusal. The validator checks that every
returned argument agrees and every operation reads equal inputs.
This [projection](../Vive/Compiler/Optimization/Reader.lean)
requires typed inputs. Its provider obligations are listed with the
claim. Try `./dev coverage surface/spec/examples/checked-division.vive quotient`.

`nativeTransfers` checks the actual call operands, window preflight,
alias handling, both exits and symbolic cleanup. Closing a
[read-only element loan](../Vive/Core/Reference/ElementLoan.lean)
preserves the slot values even when it reclaims memory. The
[argument planner](../Vive/Core/Native/Arguments.lean) handles single
windows and pairs directly. For larger groups it indexes ranges by
formal position. Several prefixes share an index of nonzero starts
by parent slot. A prefix can use a sibling's bounds check only when
that sibling starts at the prefix's end on the same parent.
The [lookup proof](../Vive/Core/Native/Transfers/Windows.lean) equates
each emitted descriptor and guard with a direct search.
The [retention check](../Vive/Core/Native/Transfers/Retention.lean)
uses the callee's input layout to show that bank cleanup keeps the
caller's original value when the worker uses a private copy.

`nativeBounds` reports
[validated access sites](loop-optimizer.md#when-a-check-can-disappear)
by origin, including those that retain a check. `scheduledBounds`
checks the transformed graph at live workers, even when the right worker
runs first. Open the named result for any additional `providerFacts`.

`nativeWordDecisions` counts the comparisons that an ordinary instruction
plan would replace with fixed branches. For each such comparison reached
from the selected root in the optimized graph, a successful Reference step
has the same target as the emitted jump. The proof follows caller inputs
and loop backedges. In [`run`](../../examples/stdlib/bytes.vive), every
call to `byte_fill` passes 170. The plan fixes its `value <= 255` comparison
even though the fill loop is in another worker. In [`edit_child`](../tests/integration/objects/storage.vive),
the caller selects `store[index]` only when `index == 0`. The generated
helper can use zero for the cell index because every call passes that value.
In [`insert_first`](../tests/integration/tooling/wrapped.vive), the zero
index passes through a `Count` and back to a word. A full-width
reinterpretation preserves every bit, so the planner can fix the
`index <= len` branch even in the called vector worker. With a variable
index, `insert_at` keeps the comparison.

In a word argument proof, a formal constant constrains reads of a word.
If a typed operation can also read an octet there, the interval includes
0 through 255 until a successful word operation establishes the value.
A specialized C body can still keep the check. The report omits
`nativeWordDecisions` if no ordinary worker plan fixes a comparison.

In the [bounded byte mean](../tests/integration/source_forms/logical_calls/packed.py),
both `n` and `data[0]` are at most 255. The sum fits in a word. When
the overflow test has a single incoming edge from that addition, the
word bounds prove that the sum is at least `n`. The worker still checks
whether adding the mean to the unrestricted `total` would overflow.

A conditional result lists the provider inputs that must retain their
values. Try `./vive coverage core/std/adler32.vive adler32_update`.
The counted loop also proves `sourceTraversal`. Both C profiles prove
`renderedWorker` and `renderedViews`.
[Reader](../Vive/Compiler/Optimization/WordDecisions.lean) · [Step proof](../../proofs/lean/ViveProofs/Renderer/Words/Decisions.lean)

`nativeOwnerDefaults` counts allocations for which the worker skips
some or all zeroes. For example, `gap` allocates six words, stores to
indices 0, 3, 4, and 5, then reads an index supplied by its caller.
The allocation needs to clear just words 1 and 2. Try
`./dev coverage core/tests/integration/initialization/owners.vive gap`.

The [producer proof](../Vive/Compiler/Optimization/OwnerDefaults/Producer/Walk.lean)
shows that the compiler computes a finite set of safe instruction sites
for each omitted word. The selected ranges contain exactly the distinct
offsets required by its analysis. The independent
[interval review](../Vive/Compiler/Optimization/OwnerDefaults/Producer/Review.lean)
therefore terminates successfully for every selected allocation. It follows both
branch outcomes, moves, loops and calls to ordinary helpers. For every
word the allocator leaves unspecified, the proof permits arbitrary
contents chosen at the moment of allocation. With the same grants,
applying all the selected defaults in any successful native lowering preserves the
[Reference result](../Vive/Compiler/Optimization/OwnerDefaults/Producer/Lowering.lean)
at every budget. This includes fault cleanup and all final memory.
Foreign providers receive the same arguments and state, and the sets
of possible final results agree.

The [C reader](../Vive/C/Owners/Allocation.lean) checks the entire
ordinary allocation statement with its slot and bank expressions,
including its refusal label and any individual stores or `memset`.
The [byte proof](../../proofs/lean/ViveProofs/Renderer/Owners/Statements.lean)
shows that these stores fit the allocation and produce exactly the selected
defaults in either byte order. For a 64-bit runtime accepted by the owner
header reader, the [helper proof](../../proofs/lean/ViveProofs/Renderer/Owners/Runtime.lean)
identifies each word still unspecified on success and justifies resuming
the procedure with any values in those cells.

A native word owner needs a representable byte extent. Its allocator
checks the requested length before creating the descriptor. The
[large-offset example](../tests/integration/initialization/owners.vive)
requests `2^64 − 1` words and takes the refusal exit on 32-bit and
64-bit targets. Literal indices in the following stores and loads
are valid C expressions even when the target cannot allocate the array.

`nativeCompaction` counts the ordinary cursor instructions across the
selected workers. Try `./dev coverage core/spec/examples/compaction-finish.vive main`.
The first read removes 41 and leaves a gap ahead of 42. Immediate close
refuses because the gap separates the kept prefix from unread elements.
Finishing moves 42 into the gap and transfers the same allocation.
[Example](../spec/examples/compaction-finish.vive) · [Library loop](../std/compaction.vive)

The reader parses each instruction in every argument layout, including
its element type, slot expressions, guard and jumps. At a reachable
instruction with matching incoming operands, the C transfer agrees with
the Reference step on refusal, the transferred value, the live regions
and the backing identity. The model allows arbitrary contents in the
gap and spare capacity. Opening at zero needs no length check,
even for an empty buffer. Other omitted guards follow from a prior
length test, an available hole or exhaustion of the unread region. When the
allocation fits the target's `size_t`, the updates avoid wraparound and
the accessed element fits inside the allocation. The caller supplies
valid typed storage, disjoint homes for the move and a matching element
representation. The C toolchain supplies the indicated assignment or
byte copy. The proof applies before the enclosing worker combines
instructions and simplifies control flow.
[Reader](../Vive/C/Compaction/Parser.lean) · [Storage model](../Vive/C/Compaction/Storage.lean) · [Instruction proof](../../proofs/lean/ViveProofs/Renderer/Compaction/Statements.lean)

`renderedCompaction` identifies the complete finish helpers in the
emitted translation unit. Each entry names the source procedure, concrete
worker, C symbol and element type. The reader checks the function's
parameters, local declaration and all five labeled blocks. On a matching
cursor, the original Core worker and C agree at every instruction
budget. If the gap or the unread suffix is empty, both return after two
steps. Otherwise, for `n` unread elements, both return after exactly
`2*n+4` steps. The result contains the kept prefix followed by the
original unread suffix. At each destination index `i`, the final cell
comes from original index `i + gap`. This holds for overlapping ranges
and for elements that themselves own storage. Cells outside the moved
interval retain their old representations. Run the same finish example
above to see the helper and its caller in one report.
[Reader](../Vive/Compiler/Rendered/Compaction/Product.lean) · [Reference worker](../Vive/Core/Reference/Library/Compaction/Finish.lean) · [C interpreter](../Vive/C/Compaction/Worker.lean) · [Correspondence](../../proofs/lean/ViveProofs/Renderer/Compaction/Finish/Correspondence.lean)

`renderedVectorInto` checks the complete consuming-vector operations
in the emitted unit. For a borrowed view of the unread elements, run
`./dev coverage core/bench/vector-cursor-slice/view.vive into_view`.
The report lists each source name, type, native symbol and operation. The reader
checks the wrapper's single cursor field, the pointer typedefs for a
shared view, the full worker bodies and the linked finish helper.
The input consists of initialized elements in a valid backing with
capacity and byte extent representable in the target's `size_t`.

| Operation | C blocks | Result |
| --- | --- | --- |
| `iter` | 3 | The cursor owns the input allocation with the read position at zero. |
| `next`, `next_back` | 4 | Success transfers the first or last unread item. Exhaustion preserves the iterator and the result pointer's old contents. |
| `len` | 4 | The count is the number of unread elements. |
| `slice` | 4 | The shared view starts at the first unread element. An empty view has a null data pointer. |
| `remaining` | 3 plus the finish cost above | The same backing and capacity hold the kept prefix followed by the unread suffix. |
| `release_empty` | 6 on success, 5 on refusal | For a consuming iterator with no kept prefix, exhaustion frees its original backing exactly once. A premature call returns the live iterator. |

These are the exact thresholds of the C interpreter, counting calls
and returns. Each budget suffices for the same selected Reference
operation. `C.Compaction.Header.inspect?` takes the runtime header
and checks the descriptor declarations, length subtraction,
slice construction and release. `helpers` connects the parsed
functions to the model, including the byte offset with the element
stride. The compiler, pointer validity, typed assignment, byte copy
and allocator hook have the same host assumptions as for finish.
[Source contract](../Vive/Core/Reference/Library/VectorInto/Model.lean) · [Product reader](../Vive/Compiler/Rendered/Compaction/Into/Product.lean) · [Runtime](../Vive/C/Compaction/Header/Execution.lean) · [Correspondence](../../proofs/lean/ViveProofs/Renderer/Compaction/Into.lean)

For a unit with all seven methods at the same wrapper and element
types, `Family.read?` returns their joint certificate. `Family.roundTrip`
allows any sequence of front and back requests, with length and slice
observations at every prefix. The original sequence equals the front
deliveries followed by the recovered middle and the back deliveries
in reverse. The native descriptor advances its read index by exactly
the front count and lowers its length by exactly the back count.
Both recovery and empty release have their stated outcomes at each
prefix. [Session proof](../../proofs/lean/ViveProofs/Renderer/Compaction/Into/Session.lean)

For `buffer.put` and `buffer.take`, the Lean API
`ViveProofs.Renderer.BufferEnd.inspect` takes a rendered product,
selected frame, service profile and instruction index. It checks the
complete C packet, including the matching typed assignment or sized
copy, length increment or decrement and both branches. Given the
corresponding initialized prefix, the push proof puts the value into
the first spare cell and vacates the Core item slot. The pop proof
returns the last resident and shortens the prefix. Both preserve the
allocation and capacity. Refusal leaves the item and buffer intact.
This interpretation assumes valid disjoint typed homes, a backing
extent that fits `size_t`, and host assignment or `memcpy` of the
declared element. [Packet reader](../../proofs/lean/ViveProofs/Renderer/BufferEnd/Read.lean) · [Endpoint execution](../../proofs/lean/ViveProofs/Renderer/BufferEnd/Step.lean)

Run `./dev coverage core/spec/examples/storage-fill-range.vive main` for
`renderedFills`. For each selected `buffer.fill` or `buffer.extend_to`,
the [reader](../Vive/C/Filling.lean) checks the complete C label, including
the range test, empty path, seed, stores, length update and both exits.
The [worker certificate](../Vive/Compiler/Optimization/Filling.lean)
checks the Core operands and both type layouts in every service profile.
If C constructs the seed snapshot field by field, the reader also checks
every initializer against its position in the declared layout.
In the [execution model](../../proofs/lean/ViveProofs/Renderer/Filling.lean),
the result represents every live Core resident. Only the length and the
written leaves inside the interval may change. Refusal preserves the entire
frame, and either outcome preserves the memory ledger. The same result
holds for overlapping [store groups](../../proofs/lean/ViveProofs/Renderer/Filling/Stores.lean)
at any alignment and for disjoint [copies of an initialized prefix](../../proofs/lean/ViveProofs/Renderer/Filling/Prefix.lean)
of whole residents. The speed plan for numeric elements wider than a
byte reuses up to 16 KiB of source elements, or a single element if it
is wider. Every copied element must already have been written.

For 2-, 4- and 8-byte numeric elements, a short fill covers both ends.
For a prefix longer than 128 bytes, the 2- and 4-byte loops write
64-byte groups. The 8-byte loop writes the first 64 and last 128
bytes, then fills the middle in multiples of 128 bytes.
The first middle store is aligned to 64 bytes when the destination
address is a multiple of the element size. The ranges can overlap
because every store uses the same captured seed.

The [managed C interpreter](../Vive/C/Storage/Parser/Filling.lean)
uses abstract addresses. It runs a completely recognized fill in index
order. [`run_ordered`](../../proofs/lean/ViveProofs/Renderer/Filling/Memory.lean)
proves the edge, word store and typed heap are independent of this
choice. Physical store counts can differ.

The model assumes valid distinct homes, an initialized
seed and live prefix, a backing byte extent that fits `size_t`, and host
implementations of typed copies, address arithmetic and `memcpy`. The
certificate starts at the individual label, after any SDK preparation or
disposal. If any statement or element layout is outside the reader's
supported forms, the row reports the procedure and PC.

For an all-zero seed a `buffer.repeat` worker can return through
[`vv_buffer_zeroed`](../runtime/vive_buffers.h) before reaching that label.
The [service worker](../Vive/C/Service/Body/Objects/Arrays.lean)
models a successful nonempty request as one allocation with every
resident initialized to zero bytes. An empty request succeeds without allocating, and
refusal leaves the output untouched. Try
`./vive coverage core/std/tests/collections/indices.vive main`.

`renderedExchanges` lists each `buffer.exchange`, `array.exchange`,
`buffer.swap`, `buffer.reverse_range` and `slots.exchange_field` in
the selected ordinary workers. Try
`./dev coverage core/tests/integration/linked_calls/exchange-owner.vive main`.
For each service profile, the reader finds the emitted C function by
its complete formal signature, locates the label and parses the whole
statement. It checks the test, both continuations and each temporary
and assignment against the Core operands and both type layouts.
A fixed array uses a direct subscript. Its declaration supplies the
element type and count. A pointer-backed store must cast to the expected
element type. A whole record snapshot must use that record's declared type,
even when another record has identical fields.
For a `repr C` record, it follows each declared member name through
nested products. Try `./dev coverage core/examples/collect_once.vive demo`
to see whole jobs exchanged with their two-word keys.
The [allocator example](../tests/integration/allocators/rows.vive) checks
the exchange in `stamp` against an array typedef that precedes the
allocator prototypes. The allocator implementation remains a host obligation.

An owner exchange saves the entire descriptor, including any observation
fields. A separate read of its payload pointer helps keep the snapshot in
registers. The reader checks that this pointer comes from the same resident.

A [loop of carried exchanges](loop-optimizer.md#which-schedules-share-an-implementation)
can enter a bulk move before reaching that label. The source history
theorem describes the full shift. The C certificate here covers the
individual exchange on the scalar path. The
[native tests](../bench/vector-shifts/loops.vive) exercise both paths.

At that label, `execution` relates the parsed C transfer to `runOp`
on the selected Core instruction. Every read of a moved leaf is
initialized. Success produces the same residents and returned item,
including owner identities and the fields of nested products. A swap
of equal indices preserves the resident. Reversal performs exactly
$\lfloor n/2\rfloor$ exchanges inside the requested interval. A sparse
exchange preserves the occupancy mask. Only the destination leaves
can change. Refusal retains the entire frame and heap. Both outcomes
preserve the Core allocation and release history.

The theorem starts with corresponding values, lengths and occupancies
in valid typed homes. Backing extents fit `size_t`. Each index denotes
its initial word until its final use. The sparse case reads
`vv_slots_has` from the supplied runtime header. The host implements
the modeled C pointer accesses, arithmetic and typed assignments.
[Unit reader](../Vive/Compiler/Optimization/Exchange/Unit.lean) · [Entry assumptions](../../proofs/lean/ViveProofs/Renderer/Exchange/Bindings.lean) · [Execution theorem](../../proofs/lean/ViveProofs/Renderer/Exchange/Product.lean)

`renderedVectorDrain` checks reversal, rotation and the eight drain
methods in the selected C unit. The drain owns a single compaction
cursor. It shares the consuming iterator’s endpoint, count and slice
bodies. To check a drain that lends its unread interval, run
`./dev coverage core/bench/vector-cursor-slice/view.vive drain_view`.
The report lists each method present in that graph. The certificate ties
the declared Core signature and its instruction body to the parsed C
worker and its callees. Each exchange moves every declared leaf once,
including the complete owner descriptor when receipts are enabled.

For a private `vector_reverse`, C can omit the first comparison if
every call from the selected root has ordered endpoints. The report
then lists `sourceEntry` and `selectedEntry`. Each graph gets an
independent interval proof. `ordered endpoints` gives `first ≤ stop`
on every arrival, including sibling calls and arbitrary provider
replies. `unreachable` means that this root has no path into the
worker in that graph. The specialized result below applies to reached
invocations. Try `./dev coverage core/bench/order-statistics/workload.vive words_run`.
[Entry analysis](../Vive/Compiler/Rendered/Compaction/Drain/Ordered.lean) · [Specialized reversal](../../proofs/lean/ViveProofs/Renderer/Compaction/Drain/Ordered.lean)

| Operation | C blocks | Result |
| --- | --- | --- |
| `vector_reverse` | On success, 5 for \(w=0\) or \(8+5\lfloor w/2\rfloor\) for \(w>0\) | Reverse the selected interval of width \(w\) in place. Invalid bounds preserve the vector. |
| `vector_rotate` | At most \(31+6w\) | Exchange adjacent intervals while preserving order in each. Both empty-side cases succeed immediately. |
| `vector_drain` | Rotation plus 7 on success | Place the surviving prefix and suffix before the selected sequence, and open the cursor at their boundary. Invalid bounds retain the vector. |
| `vector_drain_next`, `vector_drain_next_back` | 4 | Transfer the chosen endpoint. Exhaustion preserves the cursor and the result pointee. |
| `vector_drain_len`, `vector_drain_slice` | 4 | Return the unread count or a contiguous borrow. The empty view has a null pointer. |
| `vector_drain_finish_empty` | 5 | Return the surviving vector when empty. Otherwise retain the drain. |
| `vector_drain_close` | \(12+7n\) | Drop the \(n\) unread elements from the front and recover the surviving vector. |
| `vector_drain_discard` | \(15+7n\) | Close the drain, then drop the recovered vector. Its destructor visits the survivors in reverse order and frees the backing. |

Each C block count suffices for the corresponding Core invocation. It
includes the calls to nested Vive workers. The drop at each iteration
has a separate runtime release plan. Given represented payloads and a
paired initial ledger, replaying the emitted calls through the checked
header produces the same allocation and receipt effects as Core. The
model uses disjoint typed homes, a live backing whose byte extent fits
`size_t`, and C implementations of the stated assignments and allocator
hooks. [Issued definitions](../Vive/Compiler/Rendered/Compaction/Drain/Product.lean) · [Exchange proof](../Vive/C/Compaction/Rearrange/Exchange.lean) · [Drain operations](../../proofs/lean/ViveProofs/Renderer/Compaction/Drain/Methods.lean) · [Release ledger](../../proofs/lean/ViveProofs/Renderer/Compaction/Drain/Releases.lean)

For a unit with all six primary methods, `Family.read?` certifies the
constructor, both endpoints, count, slice and finish for one drain type.
`Family.roundTrip` proves that after any sequence of endpoint requests
the front deliveries, remaining view and reversed back deliveries
reconstruct the original selected interval. The physical read position
is the survivor count plus the number of front deliveries, and the
buffer length decreases by the number of back deliveries. For disposable
elements, `disposable?` selects early close and `finalizer?` selects discard.
Try `./dev coverage core/std/tests/collections/drains.vive main` to inspect
the release workers while the caller retains a transferred owner.
[Session and final positions](../../proofs/lean/ViveProofs/Renderer/Compaction/Drain/Session.lean)

`nativeTagDecisions` counts fixed variant tests in the ordinary
instruction plans. The proof follows the possible tags through construction,
borrows, failed tests and calls. At a fixed test, `CaseEmission` identifies
the variant declaration and the C statement for the Reference outcome.
On success, the payload slots receive the arm’s fields in declaration
order, by value or by address for a borrow. On refusal, the statement
jumps to the refusal edge without assigning a payload. The supplied
frame establishes the range of the active tag. For a scheduled task with
destination storage, the arena certificate supplies the typed values on
the path to each live activation. Try
`./dev coverage core/std/tests/sync/tasks.vive grouped`.
[Variant solver](../Vive/Core/Optimize/Variants.lean) · [Field transfers](../Vive/Core/Native/Instructions/Aggregates.lean) · [Emission proof](../../proofs/lean/ViveProofs/Renderer/Variants.lean)

Try `./vive coverage surface/tests/structured/holdouts.vive late_trap`.
Its private C worker checks the sum against the named interval before
writing the `Failed` tag and both payload words. On refusal it leaves
the output alone. The [worker proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Providers.lean)
pairs the original graph with a complete C group, including typed
unsigned arithmetic and constructors whose active payload contains
zero or more `uint64_t` members. It checks the `uint8_t` discriminant
and member order against the specialized declaration. A
`renderedWorker` proof does not establish a public C layout or adapter.

The [mapped worker reader](../Vive/Core/Native/MappedC/Bodies/Context.lean)
uses the source slot to interpret a C `uint32_t` local. It can hold
a `u32` argument or the low 32 bits of a `word` before a mask.
The [paired operation proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Values.lean)
checks the conversion and the mask in the latter case.

Try `./vive coverage surface/tests/numeric/signed/records/source.vive helper`.
If the sum leaves the declared interval, the callee returns a negative
status and the caller follows its fault edge. The
[worker proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Faults.lean)
pairs this status with a Reference fault. It counts the jump to shared
cleanup and the signed return as one instruction. The
[reader](../Vive/Core/Native/MappedC/Bodies/Faults.lean) checks every
caller continuation. Each unwound frame has forgettable slots, and
each C cleanup call addresses a product of the declared pointee type
whose destructor has an empty body in the same unit. A parent
struct, variant or array can have an empty destructor if all of its
children do. The [emitter](../Vive/Core/CLayout.lean) skips calls to
earlier empty helpers and keeps the order of the remaining calls. The heap
remains unchanged. A fault has no live results.

When the same scalar is passed twice to an aggregate worker, the C
call can supply two private compound literals. The
[argument reader](../Vive/C/Mapped/Worker/Parser/Blocks.lean) checks
each initializer and carrier against the selected input. Each copy
has its own address. Only arguments that alias the original cell can
write it back. This interpretation uses the runtime definitions of
`VV_LITERAL` and `vv_arg_address`. The
[worker example](../../proofs/lean/checks/MappedC.lean) rejects a call
that passes the same restricted pointer twice.

The worker reader finds record layouts alongside foreign declarations in
[`create_box`](../../surface/tests/modules/composition/provider.vive).
Try `./vive coverage surface/tests/pattern-in-scope/provider.vive open_reader`.
The callee builds a temporary and moves it to the result. C writes the
fields directly to the result and jumps at the move label. The
[frame proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Stack.lean)
checks the field order, destination and both successors. A step
entering an omitted move must establish the value at its destination.

In `./vive coverage surface/tests/modules/composition/provider.vive release_box`,
the selected worker drops one opaque record and returns. The [disposal proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Disposal.lean)
checks the declared hook and the order of its word arguments.
Reference consumes the input and preserves its heap. C calls `release_value`
once, then returns the same status. The effects of that void call belong
to the host. The proof assumes the hook returns normally.

A worker can edit a field in its local copy of a record. The C
compiler can keep that record whole and write a member like `s4.f0`.
The [field reader](../Vive/C/Mapped/Worker/Parser/Fields.lean)
can represent one private struct as distinct cells in declaration order.
The emitted typedefs determine each field's worker type.
It checks each reachable branch, call and jump for whole or field use.
At a plain jump the model can open the struct or reassemble it.
[ProductMove.same_frame](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Retention.lean)
proves that switching between these representations preserves every
physical cell when the field list is complete and disjoint. The
[worker example](../../proofs/lean/checks/MappedC.lean) also rejects
an edit to the caller's record.

In the [forwarders](../../surface/tests/modules/forwarders/bindings.vive),
`accept` returns `Ok` and `refuse` returns `Err`. Both calls complete
successfully. The proof checks the caller’s continuations for every
status the helper can return. An external provider can still return
either status.

Try `./vive coverage surface/tests/results/matched.vive route`.
The C worker tests `Ok` before reading its payload. On the other
edge it reads the `Err` payload without another test. When a
constructor or an earlier test fixes the outcome, the [reader](../Vive/Core/Native/MappedC/Bodies/Products.lean)
checks each incoming path. To skip an arm, it requires evidence that
the arm is excluded. To read an arm unconditionally, it requires
evidence excluding every other arm. The
[proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Products.lean)
establishes that only the active payload is read.

For `route`, `renderedExport` covers the public call too. Its
[adapter](../Vive/C/Mapped/Worker/Staged.lean) takes a `uint64_t`
and a pointer to a writable snapshot. It rejects inputs outside
`0..10` before calling the worker. Success sets `ready` to 1 and
publishes the tagged result, including `Err(20)` for input 0.
Refusal leaves the caller's destination unchanged. The
[staging proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Staged.lean)
relates the C call to the retained graph with the same provider
state. With unsigned or boolean inputs it can also check a single
`uint64_t` output, including a boolean published as 0 or 1. C layout,
pointer validity and preprocessing remain assumptions.

Try `./vive coverage surface/tests/records/patterns/named-match.vive run`.
Each arm contains words, booleans or nested records. The reader
resolves member types through the same C unit and checks each
transfer against its worker slot. The [representation
proof](../../proofs/lean/ViveProofs/ABI/Mapped/Representation.lean)
pairs each initialized C member with its source value. A bare
destructor call has no effect when the unit defines an empty
helper for that exact C type. Overwriting the outer record
preserves the copies that the procedure took earlier.

Try `./vive coverage surface/tests/public-outcomes/entry.vive pick`.
This [adapter](../Vive/C/Mapped/Worker/Snapshots.lean) takes two
snapshots and a boolean. It checks each input's alignment, byte
range and separation from the result before reading its ready byte.
It bounds each tag and validates the active payload before copying
either input into a worker local. The
[proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Incoming.lean)
checks the ordered predicates against the source declarations.
A failed preflight preserves the caller's result and service state.
Equivalence on admission assumes typed arguments, initialized active
members matching the source values, and the stated C sizes and
alignments.

For two staged words, try
`./vive coverage surface/tests/build/library/outcome.vive run`.
The input must lie in `0..=9` and the two destinations must have valid,
disjoint ranges. The [admission proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Public/Entry.lean)
checks the declared input bounds and both destinations. On success the
wrapper writes the flag and value in order. A refusal leaves both
objects unchanged.

For nested products, try
`./vive coverage surface/tests/records/native/products.vive reduce`.
The reader follows each field in C declaration order and checks the
destination type. The [projection proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Products.lean)
reads the same path in the Core record and keeps that record live.

A private call can receive a fresh result in the cell where Core
moves it next. The [return proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Calls.lean)
checks the actual destination and the other live cells on each
possible exit. The C jump over the copy counts as one step, just
like the Core move.

A constructor can also write a nested record directly into a chain
of one-field wrappers. For the conditional speed expansion,
the reader checks both branches and their common successor. Each
field assignment must copy the corresponding source path. The
[constructor proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Wrapped.lean)
shows that the complete ordered sequence builds the same value as
the whole assignment. Each remaining Core pack still costs one C jump.

Try `./vive coverage surface/spec/examples/value-record.vive between`
for unsigned byte comparisons, or
`./vive coverage surface/tests/numeric/signed/outcomes/source.vive record_boundary`
for a signed field inside a returned variant. The reader checks the
width and signedness of C slots, members and integer casts. The
[integer proof](../../proofs/lean/ViveProofs/ABI/Mapped/Bodies/Integers.lean)
relates each operand to its mathematical value. A signed value uses
its two's complement bits in a Core word. A `u8` occupies a Core
octet. The worker and public reports still require the complete
group and adapter to qualify.

For a signed input snapshot, run
`./vive coverage surface/tests/numeric/signed/records/source.vive helper`.
The public report also checks the worker status. Try
`./vive coverage surface/tests/numeric/signed/outcomes/source.vive produce`
to see how a returned `Err` can succeed. The wrapper publishes its
result only on status one. An arithmetic fault returns false and
leaves the destination unchanged. The
[public proof](../../proofs/lean/ViveProofs/ABI/Aggregates/Signed.lean)
compares each instruction budget of the selected original graph and
its worker group, with initialized inputs, passive cleanup on faults
and no provider calls. If a fault is reachable, `renderedExport`
can be proved while `workerSafety` is refuted.

`nativeTrust` lists external bindings, host types and open dispatch.
Native layout, C rendering, other optimizations, Clang, providers and
the OS remain trusted. A proof of an emitted access or transfer does
not establish whole-program equivalence to machine code.

## Read the JSON interface

The [interface types](../Vive/Core/Declarations/Interface.lean) define the
information available to a frontend. The [encoder](../Vive/Core/Declarations/Encoding.lean)
defines the JSON field names and when optional fields appear. File queries
visit the entry module first, then imports depth first in source order.
Shared and cyclic imports appear once at first visit. Procedures and nominals
each retain textual order within a module.

| Object | Fields to use |
| --- | --- |
| `procedures[]` | `name`, ordered type `params`, `keyParams`, `orderParams` and ordered `formals`. Optional fields describe finite type domains, methods, requirements and deadlock policy. |
| `formals[]` | `name` is the physical slot spelling, including backticks on [protected roles](../spec/SPEC.md#vc-002). `ty` is resolved, with distinct type parameters and nominals and recursively encoded type arguments. `entry`, `ok` and `err` give occupancy. `loanFrom` identifies one parent, `loanFromAny` lists alternative parents and `pairedFrom` identifies a pair. |
| `nominals[]` | Type parameters, resource and host classification, `constructible` for access to the representation, and readable `fields`. A private representation can expose a `read` field. Optional fields describe anchors, variants, derived operations and native layout. |
| `byteLayouts[]` | Published `bytefields` declarations, including re-exports. Use `--within` to include local and selected names. Each has `name`, `sizeBytes` and ordered `fields` with `name`, `offsetBytes`, `widthBytes`, `layout` and `byteOrder` (`big`, `little` or `null` for one byte). |

In Lean, import [`Vive.Core.Declarations.Reader`](../Vive/Core/Declarations/Reader.lean)
to read a saved row. In the `Vive.Core.Declarations` namespace,
`Procedure.ofJson` and `Nominal.ofJson` return the published signature or
a diagnostic. A saved signature does not establish admission of a linked body.

A named integer has `kind` set to `domain` and a `name`. A declaration
such as `domain Tag = u8` has `"storage":"u8"`. A declaration such as
`domain Offset = -5..=9` has `"bounds":[-5,9]` with inclusive endpoints.
An interval has no declared bit width.
If a worker queries `T.bit_width` and the caller supplies `W:integer` for
`T`, the caller's contract requires a declared width for `W`. This also
holds when the other arguments are fixed, as in `measure<W,u8>(n)`.
For `W:float`, the floating bound already supplies the width.
Similarly, `all_bits_valid<T>()` requires a C object representation
for `W`. If an earlier approval omitted this `cObject` requirement,
review the caller's contract after rebuilding the supplier.

For example, `pub bytefields Form 12 id:u32be@0 size:u32be@4 kind:u32be@8`
places `Form.kind` at offset 8. `bytes.read kind view Form.kind ?` still
needs a valid view and checks that the field fits. The layout describes
positions. Use `ofSource` to retain byte layouts when querying loaded
texts. `ofProgram` starts after expansion.

### Resolve generic requirements and returned loans

If a type argument is missing or the call's inputs disagree, the
diagnostic names the source procedure and the parameter. For example,
neither input of the [cached slice sorter](../bench/slice-bound-sort/README.md#cached-key-sorting)
determines its key type. Supply the type arguments at the call.

If the inputs agree but a returned scalar loan conflicts with its
destination, the diagnostic names both reference types. To keep the loan,
borrow the same type in each arm. To read a value, give the result a
scalar type that can receive either arm, as in
`v:u16 := if flag then &a else &b` for `a:u8` and `b:u16`.

When an imported procedure requires a property that a concrete argument
lacks, the error identifies the source procedure at the call site. In the
[buffer transfer example](../spec/examples/storage-affine-transfer.vive),
`buffer_send` requires a mobile element. `LocalTicket` lacks that permission.

A helper using `ref.hash` on `ref<T>` requires `key(T)`. Passing `ref<A>`
propagates `key(A)` to the caller. `keyParams` and `orderParams` include
unconditional inferred and declared bounds in parameter order. A key
already supplies ordering. The optional `requirements` array contains
the remaining type properties and method duties. For example, comparing
two `slice<T>` values infers `integer(T)`. Each caller must retain that
requirement or supply a concrete integer type.

Generic `int.*` operations also infer `integer`. An `integerValue`
requirement asks the chosen domain to contain the stored `value`.
`integerOperand` asks the underlying representation to contain the
operand `value`. Checked shifts require `integerWidth`. Wrapping and
bitwise operations require `integerBits`, a width with every bit
pattern allowed. A nominal interval supplies neither, even if its
bounds cover the full word range. Each requirement names the `type`
to substitute. [Integer example](../tests/integration/integers/generic.vive)

Lending the bytes of a typed view infers `bytePlain` on its **whole
element type**. The requirement has a `type` field. For example, a
generic caller may list `Pair<T>`. Individual scalar fields can accept
every bit pattern while the complete record contains padding. Vive
checks the layout after substituting the caller's type arguments.

- A `binding` names a method and its type tuple. A known nominal receiver
  propagates the implementation's duties through private forwarding calls.
  For example, a vector comparator can require `same_vector_dedup_items<P,T>`.
- When a worker’s safety depends on its type arguments, `workerSafe` names
  the visible procedure and the types to check. In the [two-worker example](../tests/integration/requirements/workers.vive),
  the public interface names `inspect` and reports `selectedCall` on `pair`
  for the private worker. `--within` names both workers. The
  [importing file](../tests/integration/requirements/shadow.vive) re-exports
  only `pair`. Its public row reports `selectedCall` on `pair`.
  Inside that file, `workers.inspect` names the imported worker and
  `inspect` names the local one.
- A `selectedCall` names an application to check once its types are known.
  An exact override can replace a receiver or default and remove its duties.
  For a private choice, the public row names the enclosing public procedure.
  `--within` can name the deciding method and show the originating operation
  or call location for a local duty. Generated slice workers use the authored name.
- A `permitted` requirement names resources by position in the
  callee's source frame. For a callee taking an exclusive slice and
  then a record, `sync@1.fd` grants access to `fd` in the second
  input. The worker's private slice bounds take no positions here.
- A static method's `methodBindings` lists concrete type tuples. An empty
  array means the source declares the method without a concrete binding.
  In the [ordering example](../bench/static-methods/order.vive), `compare_by`
  publishes two policy types and the implementing `rank` procedures stay private.
  If an implementation is missing when a generic caller is instantiated, the
  diagnostic points to the call and names both concrete instances. In the
  [missing-policy example](../spec/examples/static-missing-policy.vive),
  `helper<Unbound>` needs a binding for `mix<Unbound>` at line 4.
  If a generated split or range adapter needs the binding, the diagnostic
  names the source method and points to its declaration.

A recursive specialization is unbounded if it can repeatedly wrap a type
parameter in another constructor. The diagnostic identifies the growing
parameter and the call or record field that introduces the wrapper.
In the [receiver example](../bench/static-methods/unbounded-receiver.vive),
`score` dispatches back to `step` with `buffer<V>` in place of `V`.

An `anchor` names the referent type that a scoped record needs. In the
[position example](../bench/scoped-records/host-boundary.vive), `HostPosition`
requires `HostRoot`. The `pos` output of `host_position` has `loanFrom` set
to `view`, identifying the particular input that must stay live. Generic
anchors retain their type parameters.

In the [two-field example](../bench/scoped-records/projected.vive),
`opaque record LeftPosition anchored Boxes via left inner:Position`
ties `inner` to `Boxes.left`. Packing and unpacking require a projection of
that exact field from that exact view, even if a sibling has the same type.
External callers see the outer anchor. Inside the declaring module
`anchorField` also names `left`.

## Host and conditional duties

A borrowed `host` schema reports `hostView: true` even when empty or unused.
Ordinary records, resources and opaque host-owned records omit the field.
A connector needs the exact Boolean `true` from a supported checked query
to identify a host view. Missing metadata from an older query is unknown.
The marker describes the schema. Construction, lifetime, execution and
field access still follow Core admission rules. Even a public host schema
with `constructible: true` cannot be packed or stored as a borrowed value.
Write `host Row id:word` for a local name or `pub host Row id:word`
to let callers select it. A re-export keeps the host marker. To compare
public, lexical and snapshot queries from both declaration engines, run
`python3 surface/tests/interfaces/check_host_kinds.py` from the repository root
with the pinned Lean toolchain on `PATH`.

`resource` classifies a declaration. An ordinary record with
`resource: false` can contain a live cursor that requires explicit cleanup.
A checked drop needs an implicit disposer. An ordinary `err` follows its
declared exit, while a fault unwinds live caller slots.

A `dispose` duty with `ifFault` applies when the named callee can fault.
A generic holding `T` across `forwarded<P>` can accept a mandatory ticket
with a non-faulting policy. A faulting policy requires a disposer for the
same ticket. Core substitutes both the held type and the application at
each call. A hidden condition becomes a public `selectedCall` for concrete
admission. See the [expected public declarations](../bench/static-methods/conditional-duties.json).

Submit the complete lowered client for admission. A foreign leaf requires
its declaring module's host grant to execute.

## Verify the interface

From `core/`, replay the public query against its fixtures and check the
visibility theorems.

```sh
python3 bench/declarations/check.py
lake env lean bench/declarations/Visibility.lean
```

The [replay](../bench/declarations/check.py) builds the declaration tool and
checks cursor exits, error payloads, returned loans, selected aliases, visible
fields, source snapshots and rejection of an invalid imported private body.

The [visibility theorems](../bench/declarations/Visibility.lean) characterize
the [access rules](../Vive/Core/IR/Record.lean) for every module and
for an external caller. Host ownership rules out both operations.
`localOpen` requires an empty method table. Only the declaring module
may open a private record or resource. `localRead` grants permission when
the caller may open the record or the field is explicitly readable.

To check the deque edits and proof verdicts above, build the query tools
and run the [tooling regression](../tests/integration/tooling/inspection.py)
from `core/`.

```sh
lake build vive viveCoverage
python3 tests/integration/tooling/inspection.py
```

For the Lean audit and program checks, run `./dev check formal` from the
repository root.
