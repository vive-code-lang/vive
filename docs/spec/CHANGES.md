# Specification changes

Use this record to upgrade from a pinned edition. Find the draft or contract revision printed at the top of your [Surface](../../surface/spec/SPEC.md) or [Core](../../core/spec/SPEC.md) reference, then review the newer entries for the shared rules your program uses. Each entry describes the interfaces and evidence at that revision. For the current target policy and executable clients, follow the [CPU release checks](CPU.md#release-checks).

When a contract changes, prepend an entry naming the edition, contract revision, affected rule IDs and any caller migration. The source-review tool appends its commit and review reason to this record. See the [paired change procedure](README.md#a-change-to-either-language).

## Draft 490 / contract 502 — Declare host effects at disposal

Use `dispose clobbers_fp c` or `dispose clobbers_fp via` when release
can change floating-point controls. The effect follows owned fields
and separate workers. Deterministic code restores controls after
disposing of the whole value. Unmarked disposers keep their existing
promises (VC-001, VC-007, VC-013). When a threaded release can interrupt
a control scope, the entry masks cancellation through retirement and
publication (VC-009).

[Python references](../../core/packages/cpython/README.md) use this
effect. An integer-only caller can now observe a finalizer’s control
changes on implicit drop. Wrap a host transaction in
[`WithSavedFP`](../../core/std/native-services.md#run-with-the-default-floating-point-environment)
to restore incoming controls and retain accrued exception flags. A
`noescape saved_fp` driver does not discharge arithmetic requirements.
Rebuild packages and archives that depend on the changed declarations.

## Draft 489 / contract 501 — Scope native calls and cleanup

A [default-control callback](../../core/std/native-services.md#run-with-the-default-floating-point-environment)
determines independently whether its host calls must preserve floating-point
controls. Outside a strict callback the same helper can observe changes
made by successive host calls. Implicit `dispose via` supplies default controls
when required and restores the caller’s controls on either exit (VC-001,
VC-013). Rebuild native objects and archives to pick up the change.
Existing callers and the ABI stay the same.

Dropping a [Python reference](../../core/packages/cpython/README.md)
preserves controls even if it runs a finalizer. Use `py_release(move item)?`
when later host calls need to see the finalizer's effects.
The [nested callback and disposer example](../../core/tests/integration/packages/native_services/client.vive)
exercises both modes.

## Draft 488 / contract 500 — Construct a value in vacant native storage

An [initialization worker](../../core/design/packages.md#keep-one-value-at-a-stable-address)
can write a fresh result directly into the caller's storage. The
grant supplies exclusive, aligned space. Only success publishes a
disposer (VC-004, VC-013). In the standard library, use
[`build_body`](../../core/std/native-services.md#reference-counted-native-storage)
to construct at a reserved address. Existing callers need no changes.

[Python collection helpers](../../core/packages/cpython/README.md#traverse-python-collections)
retain the current dictionary entry or iterator item across a callback.
Dictionary keys must stay fixed during traversal.

## Draft 487 / contract 499 — Skip empty cleanup and borrow a stable address

A [native host entry](../../core/design/packages.md) can skip a worker
when its word inputs select an immediate success with no effects.
[Shared pins](../../core/std/native-services.md#reference-counted-native-storage)
expose their published address under the held borrow. Reference counts
remain atomic. These optimizations preserve VC-004 and VC-013. Callers
need no changes.

## Draft 486 / contract 499 — Scope the host's floating-point requirements

- [WithDefaultFP](../../core/std/native-services.md) supplies default
  controls to its callback. Strict arithmetic reachable only through
  that callback no longer requires default controls at host entry.
  Package interfaces and entry diagnostics use the same boundary.
  Custom drivers may declare `noescape default_fp` if they establish
  and restore the environment (VC-013).
- An [output pointer](../../core/design/packages.md#receive-lengths-and-values-by-address)
  can select one pointer member of a header-defined C object on
  success. Use `out:Type*.member`. Shared and per-thread word exchanges
  take a value. Remove `edit` from these inputs (VC-013).

## Draft 485 / contract 498 — Store Vive values behind native callbacks

- [Native packages](../../core/design/packages.md#retain-a-host-owner)
  can use a private Vive worker to dispose of a record. A region grant
  can lend an object at its native address, initialize it, or lend it
  for an edit. A worker that can fault needs a valid empty replacement.
  A variant can derive that value from the fields of its first case
  (VC-001, VC-004, VC-013).
- A failed indexed selection settles the same taken inputs as refusal
  by the selected worker. A reentrant host call can observe updated
  live inputs through generated forwarding workers (VC-004, VC-012).
- Native callers can use header members, constants, stateless callbacks,
  per-thread and shared words, and explicit C entry signatures. New
  [mutex and pin operations](../../core/std/native-services.md) support
  stable storage. The host supplies valid addresses, exclusive access
  and provider lifetimes (VC-013, VC-017).
- The [Python SDK](../../core/packages/cpython/README.md) supports
  callbacks bound to a Python object, exception preservation and
  capsules with typed payloads. [NumPy views](../../core/packages/numpy/README.md)
  retain their backing owner without copying elements.

Existing callers need no changes. Use the matching grants when adopting
new native providers. Keep the interpreter and the compiled library
alive until Python releases the last object.

## Draft 484 / contract 497 — Match Python keywords in place and narrow BF16 rows on Arm

- The [Python adapter](../../core/packages/cpython/README.md#bind-arguments-before-conversion)
  can match exact strings without copying the keyword dictionary. It
  retains each matched value through conversion. A key with custom
  comparison still gets a private dictionary (VC-004, VC-013).
- With the existing [native row grant](../../core/std/primitives.md),
  Arm BF16 instructions can narrow binary32 columns with signed canonical
  NaNs. The provider preserves rounding, subnormals and the caller's
  floating-point state (VC-001, VC-016). No caller changes are needed.

## Draft 483 / contract 496 — Derive arguments and metadata from declarations

- An [inline selection](../../surface/SYNTAX.md) can supply every positional
  argument of a call. Each operand is checked at its own parameter type.
  Evaluation follows selection order and stops on refusal (VC-002, VC-015).
- A [projected byte cell](../../surface/SYNTAX.md#share-column-types-across-tables)
  can include one named cell or a whole byte column. The column follows
  its declared row order. Export and lookup see the joined bytes (VC-015).
- A [Python function binding](../../core/packages/cpython/README.md#expose-a-typed-function)
  can select its readers and result conversion from the worker's signature.
  Python exceptions survive conversion. Existing callers can keep their
  explicit adapters (VC-003, VC-013).

## Draft 482 / contract 495 — Lend native windows and build Python extensions

- A granted [direct provider](../../core/tests/integration/object_providers/README.md)
  can borrow a writable window of unrestricted C elements. It receives a
  pointer and element count. Only the member bytes in that window may
  change on either exit. The descriptor and padding stay intact
  (VC-003, VC-005, VC-013).
- [C callers](../../core/tests/integration/packages/queue/frames.c) can
  reuse checked address ranges or bind a call frame. Keep a bound frame
  at its original address. Existing C++ callers can rebuild unchanged.
- [Grouped exports](../../core/design/packages.md#group-public-procedures)
  can use checked catalog keys. [Python extensions](../../core/packages/cpython/README.md)
  can bind keywords, lend or construct objects of a registered class,
  and scope thread state across native work. The adapter and any native
  providers remain trusted. [Array access](../../core/packages/numpy/README.md)
  is optional.
- The standard library adds [storage and floating-point scopes](../../core/std/native-services.md)
  and [binary16 to bfloat16 rows](../../core/std/primitives.md).
  The row conversion has the same numerical result as widening through
  binary32. Representation conversion leaves the host rounding and
  exception state alone (VC-001, VC-016).

## Draft 481 / contract 494 — Preserve owners across field edits

Fault cleanup releases a [host token](../../core/design/packages.md#retain-a-host-owner)
even while its fields are open for editing. The disposer receives the
current field values. Keep the token valid for release throughout an
edit. Explicit unpack still transfers that obligation to the declaring
module (VC-001, VC-004). Rebuild native callers to get the fix.

Python subclasses can combine [native classes](../../core/packages/cpython/README.md#define-an-importable-extension)
from the same extension. Initialize each base. Existing single-base
callers can keep their code. The Surface grammar now describes catalog
rows and byte groups in declaration fragments (VC-015).

## Draft 480 / contract 493 — Declare register writes and empty variants

Host interfaces and existing package archives keep their layouts. Rebuild
the provider to offer a newly derived initializer or fragment.

- A [register role](../../core/tools/native.md) such as `mask:!%k1`
  also declares the physical register as overwritten. Use `@mask` in
  a decorator such as `value{@mask}`. Inside an address or brace, a
  marked component now expands if its name matches a role. Use a literal
  `|` row if the assembler needs the original text. Declare any other
  implicit register writes as clobbers (VC-013, VC-015).
- A variant can [derive zero](../../surface/SYNTAX.md#construct-records-from-named-inputs)
  if its first case has no fields. A typed `..0` constructs that case.
  [Resident](../../core/std/resident.vive) holds an optional item at a
  stable address and preserves edits on both exits (VC-004, VC-005).
- In `columns first last:u16`, a name with no lexical default takes
  the next written type. In a repeated statement expansion, a fragment’s
  private locals belong to that invocation. A direct fragment such as
  `Cases [4 8] bits width` accepts a leading literal table when another
  input and an indented body follow (VC-015).
- When an [ambient conversion](../../core/design/ieee/README.md) can
  receive a subnormal input, grouped and scalar loops keep the same
  signedness to preserve the caller’s floating-point flags (VC-001).

The optional [CPython package](../../core/packages/cpython/README.md)
offers typed sequence fills and registration of extension modules
and heap types. [Half-precision row converters](../../core/std/primitives.md)
preserve signaling NaNs on eligible Arm rows when requested.

## Draft 479 / contract 492 — Share inputs and edit owned rows

Existing procedure and host interfaces stay valid. Rebuild a provider
archive to publish new [input groups](../../surface/SYNTAX.md#share-a-signature-across-procedures).
Use `..Bounds` to include `pub signature Bounds first count:word`
with the provider’s types, modes and defaults. Inspect groups and
fragments with [`vive signature FILE`](../../surface/BUILDING.md#inspect-a-call)
(VC-012, VC-015).

- Write `Name arg ...` for a statement fragment. An ordinary callable
  takes precedence. Use `expand Name arg ...` to select the fragment
  explicitly. A final tuple can supply several named results in order
  (VC-002, VC-003, VC-015).
- [Build independent owners](../../surface/spec/SPEC.md#inline-arrays-stable-cells-and-indexed-storage)
  with `using bins:buffer<word>[4] = ..0`. A failed fill drops completed
  elements. An edit of `bins[i]` keeps changes on either exit. A cell
  lends its resident’s fields and windows directly (VC-004, VC-005, VC-007).
- In [`row:bytes<u32le>`](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place),
  `row[@i]` starts at byte `i`. `row[i]` still starts at byte `4*i`.
  Both require four bytes (VC-001, VC-014).
- [`event:u8<Event> = ..`](../../surface/SYNTAX.md#select-and-combine-integer-codes)
  defaults each row to its namesake in `Event`. Numeric loop bindings
  leave literal members such as `.bits` intact. Write `row.{field}`
  for explicit substitution (VC-015).

Use [`Zero` and `EnsureLength`](../../core/std/owned-vector.md#start-with-a-repeated-value)
for fresh locals and missing vector cells. The library also supplies
[fixed word bitmaps](../../core/std/bitmap.vive),
[pairwise sums](../../core/std/pairwise_sum.vive) and
[checked rounding operations](../../core/std/primitives.md#convert-between-integers-and-floats).

[Try package edits](../../surface/EDITING.md#try-shorter-spellings-in-a-package)
with `--explain`. Check `joint` for agreement of the whole batch’s
checked declarations and instructions. Measure native speed separately
(VC-016, VC-018).

## Draft 478 / contract 491 — Borrow indexed fields and share row algorithms

Existing callers and host layouts stay valid.

### Write a caller

- [Return one value](../../surface/SYNTAX.md#return-one-value) with
  `fn make(x:word): Row`. In `-> Row`, `Row` still names a place.
  A single call after `=>` also returns when it has no value. Use
  [`invoke` to continue](../../surface/SYNTAX.md#continue-after-a-call-in-a-match)
  after a match arm (VC-004, VC-014).
- [Choose a view](../../surface/SYNTAX.md#parameter-access-and-writeback)
  with `part := if flag then input[..n] else pool.rows[id][..n]`.
  Only the selected branch checks its bounds. Bind `pool := &owner`
  to read a local or editable owner. Keep its storage live through the
  last read. A result can borrow from a shared input. Local storage
  cannot escape (VC-004, VC-005, VC-006).
- [Use operators in a static table](../../surface/SYNTAX.md#share-rows-in-static-loops)
  to generate related comparisons and updates. In C++20, enable
  [procedure names](../../core/design/packages.md#use-source-names-in-c)
  to call a typed export or pass it as a template argument (VC-013, VC-014).

### Reuse a library algorithm

- [Insert or sort rows](../../core/std/README.md#sort-rows-or-indices-by-one-or-more-keys)
  with `InsertSorted` or `SortBy`. [Fold a view](../../core/std/README.md#reduce-a-view-to-one-value)
  with an optional group width. Each item sees the preceding result.
  [Reuse a byte key’s digest](../../core/std/map.md#keep-keys-and-typed-payloads-in-encounter-order)
  across reads and edits. Collisions still compare the keys (VC-002, VC-007, VC-014).
- [Append integers](../../core/std/serialization.md#append-numbers-to-a-message)
  with `FormatNumbers` and the destination’s writer. Refusal can leave a
  minus sign or partial digits there (VC-003, VC-007).
- [Pack strided fields](../../core/std/packed-words.md#gather-strided-fields),
  [choose how extrema handle NaNs](../../core/std/primitives.md#compare-floating-point-encodings)
  or [convert numeric encodings](../../core/std/primitives.md#convert-numeric-encodings).
  `fp8_decode_table` and `NarrowFP8Row` agree with the scalar
  conversions. Short rows keep their completed stores.
  `ScaledIntegerToF32` rounds a signed fixed-point number once.
  The optional [BF16 provider](../../core/std/primitives.md#pack-two-planes-of-bf16-values)
  interleaves rows with integer lanes under the existing native grant
  (VC-001, VC-013).

### Inspect compilation and proofs

- [Package edits](../../core/design/packages.md#what-the-compiler-reuses)
  reuse unchanged plans and definitions. A fixed input can expose a
  guarded scalar operation inside the caller’s loop. [Inspect the
  plan](../../core/tools/optimizer.md#select-a-stage-or-worker) for
  group widths, division, table bounds and stride tests. A discarded
  lookup still checks its index. [Integer scans](../../core/design/loop-optimizer.md#save-a-running-sum-difference-product-or-ordered-key)
  can seed a group from the first input and publish every prefix
  (VC-001, VC-005, VC-012, VC-016).
- The [shared result proof](../../proofs/lean/checks/SharedResult.lean)
  identifies the input and field that supplied the returned bytes, even
  when several inputs have identical contents. It covers one worker and
  may decline calls or joins of several loan chains (VC-005, VC-016).

## Draft 477 / contract 490 — Construct rows on demand and borrow them by index

Existing calls and host layouts stay valid. Rebuild a provider archive
to publish a new `EmptyValue` binding.

- [Construct a list from a pattern](../../surface/SYNTAX.md#construct-records-from-named-inputs)
  with `let a:word[4] = .(static for i in ..4 => base + i)`.
  Expressions run in selection order and stop at the first refusal.
  [Local place bindings](../../surface/SYNTAX.md#name-a-place-and-choose-its-lifetime)
  can use a computed index. They capture the position once, even if a
  later statement changes the index. The row name exposes the same
  selected fields and methods as the full path (VC-002, VC-014, VC-015).
- [Assemble a table of borrowed regions](../../core/spec/SPEC.md#assembling-borrowed-byte-rows)
  with `let rows:bytes[] = [header payload[..n]]`. A helper can take
  `rows`, `rows[i][..width]` or a window of a selected source.
  The backing stays borrowed through the last use. The table belongs
  to this call. It cannot escape by borrowing an input (VC-004, VC-005).
- With [`ids.intern_empty_row(move key, edit rows)?`](../../core/std/owned-collections.md#use-a-hash-map),
  a key that already has a row skips construction. On an append, the
  map and vector reserve capacity before calling `EmptyValue<T>()?`.
  Refusal returns the key and keeps the original residents (VC-003, VC-007).
- [Visit strided bit selections](../../core/std/primitives.md#bitmaps-over-borrowed-words)
  with `BitmapStridedWords`. [`ClipBlock`](../../core/std/borrowed-iteration.md#visit-offsets-and-grid-cells)
  gives the number of evenly spaced positions that fit in the
  current block (VC-001, VC-012).
- [C++ hosts](../../core/tests/integration/open_interface/README.md#preserve-host-exceptions)
  can use `auto invocation = calls.scope()` to give each nested
  synchronous call its own exception. The enclosing exception is
  restored even if the inner call throws (VC-003, VC-013).

**Compiler and proofs**

- In a [final host link](../../core/design/packages.md#compile-a-host-export-with-its-callees),
  a worker with one caller can take its private helpers into the
  caller’s unit when a fixed input simplifies the worker. The planner
  pays for any shared copies from the old unit’s allowance. Adding
  a caller makes the next build reconsider placement (VC-013, VC-016).
- Specialization sends an ordinary instruction straight to its successor.
  It keeps one scheduler tick per instruction, including when a step
  can refuse. [Measure the cost of compiling borrowed rows](../../core/bench/optimizer/README.md)
  as you increase their number (VC-016).
- When [checking one generic procedure](../../core/design/checked-declarations.md#check-proof-coverage),
  the reader includes the exact overrides of a refusal-free default.
  This lets it prove when the caller receives a result (VC-012, VC-016).
- Reads, writes and removals in a [word map](../../proofs/lean/obligations/surface.md)
  can use a bucket from the same probe. All three reuse a proof of
  where the probe stops and what it returns. For a valid table the
  probe takes at most 20 Reference steps plus 6 for each occupied
  bucket it skips. This bound applies to word keys (VC-007, VC-012).
- A local table can [share one length](../../core/tools/optimizer.md#select-a-borrowed-byte-view)
  if all its rows have the same proven extent. [Private arrays](../../core/tools/optimizer.md#build-a-batch-before-reading-its-prefix)
  can skip a fill when every later read stays within the written prefix.
  [Fresh results](../../core/tools/native.md#native-instructions-and-module-selection)
  can go into vacant caller storage (VC-003, VC-005, VC-016).
- The loop planner can group [running AND, OR and XOR](../../core/design/loop-optimizer.md#save-a-running-and-or-or-xor)
  over 8-, 16- and 32-bit cells. Lean proves the prefix arithmetic.
  [Bounded accumulators](../../core/bench/optimizer/word-narrow/README.md)
  can use narrow storage alongside independent floating-point operations.
  A [floating quotient](../../core/design/loop-optimizer.md#reading-a-lane-schedule)
  can use bounds from both original integers without changing the order
  of rounding or suppressing a divide-by-zero exception.
  The [coverage report](../../core/design/checked-declarations.md#check-proof-coverage)
  lists the proofs available for each export. Native lowering and the C
  toolchain have separate obligations (VC-001, VC-016).

## Draft 476 / contract 489 — Reuse operations across records and libraries

Full procedure names and host layouts stay valid. Repack a library to
publish new receiver names or include typed operations forwarded from a
provider. Clients can then link using the archive alone.

**Writing procedures**

- With [`namespace vector for Vector`](../../surface/SYNTAX.md#call-a-method-on-a-place),
  a caller can write `queue.push(move item)?`. A type-specific method
  or a visible free `push` takes precedence. Use the full name if two
  libraries offer the same shorthand (VC-004, VC-012).
- A call alone in a [match arm](../../surface/SYNTAX.md#continue-after-a-call-in-a-match)
  returns from the procedure. Write `=> invoke save(edit item)?` to
  continue after the match. A one-line `guard` also continues on
  success. If a call in a loop introduces a scalar result, the name
  starts vacant on every visit, even with a fallback assignment (VC-012).
- A [fragment](../../surface/SYNTAX.md#capture-a-value-in-a-fragment) can
  keep its bindings private with `local ..`. Local functions resolve
  in their lexical scope and can use `=>` for one default-typed result.
  A [family](../../surface/SYNTAX.md#choose-arithmetic-defaults) can
  supply arithmetic defaults. Write `defaults ..Counters word checked`
  to override its mode (VC-001, VC-012, VC-015).

**Owning and borrowing collections**

- A [private product](../../surface/SYNTAX.md#construct-records-from-named-inputs)
  can declare `derive zero(mask: word.max)`. A typed `..0` initializes
  the mask and recursively constructs the other fields, even in a module
  that cannot see them. Ordinary field defaults stay independent (VC-004).
- [`WithSlot`](../../core/design/packages.md#keep-private-state-between-c-or-c-calls)
  restores an edited resident on fall-through or propagated refusal.
  An explicit `fail` skips refusal handlers. Use `guard` when they
  must run (VC-004, VC-005).
- [`UpdateMapValue`](../../core/std/owned-collections.md#edit-one-binding-or-several)
  retains edits to an existing value on refusal and inserts a fresh value
  only on success. Use [`ids.intern_row(move key, edit rows, move initial)?`](../../core/std/owned-collections.md#use-a-hash-map)
  for an append-only index. A repeated key keeps its row. Refusal returns
  both offers without assigning an ID (VC-004, VC-005).
- [`all_bits_valid<T>()`](../../core/tests/integration/objects/README.md#measure-storage-without-creating-it)
  reports whether every field bit pattern of a C object is valid.
  Byte loans must also account for padding. [Borrowed sorts](../../core/tests/integration/object_views/README.md)
  can repair longer runs if each read is guaranteed to succeed (VC-005).
- [`instantiate StableRadixFields order Row [time station]`](../../core/std/README.md#sort-rows-or-indices-by-one-or-more-keys)
  sorts stably by station, then time, using each field’s integer ordering.
  [Floating-point order keys](../../core/std/primitives.md) let callers choose
  where NaNs sort and treat both zeros as equal. [`uleb64_prefix`](../../core/std/serialization.md#binary-frames)
  classifies short, overflowing and redundant encodings (VC-001, VC-014).

**Native callers and optimization**

- Use [`VIVE_CODE_TABLES`](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)
  to enumerate public code families and their members from C or C++.
  [Place workers together](../../core/design/packages.md#compile-a-host-export-with-its-callees)
  to share private callees. Use `separate` to keep a worker on the external ABI.
  Inline entries can initialize empty local stores. A small literal
  constructor can share the caller’s compilation unit (VC-013).
- Use [`instructions .. low high:%zmm[2..4]`](../../core/spec/SPEC.md#native-assembly)
  to bind register names. [Prefetch](../../core/std/native/prefetch.vive)
  requires a separate grant. [Transpose](../../core/std/README.md#transpose-strided-matrices-and-packed-panels)
  can extract a prefix of each packed record in blocks (VC-013).
- [Core](../../core/design/loop-optimizer.md) carries disjointness through
  returned loans, selects read widths before loops and shares repeated
  field encodings. It can narrow bounded casts and combine pure Boolean
  comparisons. [Ambient unsigned conversion](../../core/design/ieee/README.md)
  rounds a full word to binary64 under the caller’s rounding mode (VC-001, VC-003).
  When a constant travels through several calls, the proof records which
  callers supplied it. The emitted-C proof covers only some optimized
  reads, fills and masks. Check the scalar export with
  `vive coverage FILE ENTRY --without loop-lowering` (VC-016).

## Draft 475 / contract 488 — Shared layouts, templates and host results

Existing host signatures and data layouts are unchanged. Check [published templates](../../core/design/packages.md#publish-source-templates) on upgrade. Each selected file now publishes the templates it re-exports. If two definitions share a name, make an implementation dependency private or give one definition a distinct name (VC-012, VC-015). Repack older archives if they share the [vector initializer](../../core/std/owned-vector.md#start-with-a-repeated-value) with a new source dependency. It now lives in its own module.

- [Returned loans](../../surface/spec/SPEC.md#returning-a-loan-or-storing-it-in-an-anchored-value) can omit the origin when an ordinary function retains one compatible lender. Name the origin when several inputs qualify. In an [inline open interface](../../surface/spec/SPEC.md#choosing-a-dynamic-implementation), the first input defaults to `&Self` and lends each shared reference or slice result. The checker verifies the same contracts as for written annotations (VC-004, VC-005, VC-013).
- To lend several rows at once, use [`ByteRows` or `ByteRowsMut`](../../core/std/primitives.md#work-with-strided-rows). All rows are open before the loop starts. Mutable rows must be disjoint. For more dimensions, [`byte_layout_axes`](../../core/std/primitives.md#check-whether-cells-overlap) normalizes the axes and `layout_relation` checks for overlap. Treat `undecided` as a request for a more precise check (VC-003, VC-005, VC-014).
- [StableRadixRows](../../core/std/README.md#sort-rows-or-indices-by-one-or-more-keys) sorts rows by projected keys. Short and ordered inputs need no scratch. For another algorithm, [`WithScratch`](../../core/std/README.md#borrow-temporary-rows) lends zeroed rows from a local array or a temporary vector. Inline entries can now release a local store via the same library disposer used during fault cleanup. Use [`view_median_index`](../../core/std/COVERAGE.md) to select a pivot without editing a view and [`byte_pool_at`](../../core/std/map.md) to borrow a key and payload from one row (VC-004, VC-005, VC-014).
- One [template argument](../../surface/SYNTAX.md#pass-a-mixed-input-list-through-a-template) can supply several typed inputs. A fragment's indexed locals stay private, even when passed to another fragment. [Static catalogs](../../core/design/packages.md#derive-a-lookup-from-several-code-families) can take caller-supplied blocks of rows. Positional catalog rows and [statement fragments](../../surface/SYNTAX.md#share-rows-in-static-loops) accept trailing defaults. Omit the suffix of `TextRows` for an empty suffix, or the value of `Fill` or `FillRange` to write zeros. Use `Cases` to run a block for each matching key, including duplicates (VC-007, VC-012, VC-015).
- Compare a signed integer to a list such as `x in [-128 0 127]`. The subject runs once, even if it is a call that edits a value. An alias such as `range<0,40,i8>` now checks the list against its signed storage width. If a member is too large, remove it or widen the subject explicitly. Use `~x` to complement an integer at its own width. For `x:u8` with value 1, `word(~x)` is 254. Widen it first to flip all 64 bits. Convert a restricted value to a full integer type before complementing it (VC-001).
- [Assembly fragments](../../core/tools/native.md#native-instructions-and-module-selection) can select and repeat instructions from a table. Write `{name}` to substitute a name in an instruction, including after an Arm `#` immediate marker. You can group exact file names in [`native.trust`](../../core/design/packages.md#select-a-native-standard-module). Imports never extend the grant (VC-012, VC-013).
- [`IntegralFloat`](../../core/std/primitives.md#convert-between-integers-and-floats) rounds binary16, bfloat16, binary32 or binary64 inputs to an integral value in the same format. The caller chooses how to handle subnormals and NaNs. [`transpose_bands`](../../core/std/README.md#transpose-strided-matrices-and-packed-panels) checks the source and destination rectangles before using NEON. If it refuses, the entire destination stays unchanged (VC-001, VC-003, VC-013, VC-014).
- C++20 callers can convert [direct floating-point fields](../../core/design/packages.md#collect-results-in-c20) with `vive::borrowed::values` and `bits`. The conversion copies a record by value and preserves NaN payloads and signed zeros. Borrowed and editable records retain their original storage (VC-005, VC-013).

[Typed views](../../core/design/loop-optimizer.md#copying-and-filling-typed-ranges) expose short array transfers through record constructors and fixed fills with checked fallback. Core can check the length of a scalar slice once for a
[counted traversal](../../core/design/loop-optimizer.md#scalar-slices-in-a-counted-traversal).
If the check fails, the original loop preserves earlier writes and the first
refusal. A pure selection after a floating-point operation can join in each lane without moving the operation or changing its flags. Worker planning follows read-only array fields through calls.
A smaller specialization of a traversal can share its caller's unit
when each remaining helper costs at most one instruction. These changes keep the ordinary checked program as the reference for results
and effects (VC-003, VC-016).

## Draft 474 / contract 487 — Typed byte windows and simpler package builds

- Use [`BEF32`, `LEF32`, `BEF64` and `LEF64`](../../core/std/primitives.md#index-whole-cells) to address complete floating-point encodings. When changing a byte offset to a cell index, remove the multiplication by the cell width. An exported view still measures its length in bytes. Integer [classification and canonicalization](../../core/std/primitives.md#compare-floating-point-encodings) also cover binary16 and bfloat16 (VC-001, VC-005, VC-013).
- A repeated call may reuse an unnamed, unanchored result if its type permits `forget`. Surface evaluates the inputs first. Core checks that no loan on the old result remains live (VC-002, VC-003, VC-004, VC-015).
- A trusted [instruction block](../../core/tools/native.md#native-instructions-and-module-selection) can use `operand scratch` to change private copies of input operands. The host compiler assigns their registers. The caller retains its original words and view descriptors (VC-005, VC-013).
- In a [package manifest](../../core/design/packages.md#declare-dependencies-and-exports), `sources = "scan format"` selects `scan.vive` and `format.vive`. Use a path array for a filename without a suffix or with spaces. Features and `templates` accept the same notation. You can group [private workers](../../core/design/packages.md#compile-a-host-export-with-its-callees) from one file, as in `local = ["scan.vive#read skip"]`. Native grants retain their full origins (VC-012, VC-013).
- To match the equal-key order of a heap that moves an equal child up and prefers the right sibling, use [`view_heap_move_equal(edit rows[first, count])?`](../agent-guide.md#sort-by-a-key). This is an unstable sort. The caller checks the slice before the first write. The ordinary view sort retains its tie rule (VC-004, VC-005, VC-014).

Package checking reuses allocated procedure bodies when only call names change.
It can request the helpers of a computed table before finishing admission.
Those helpers remain outside the runtime graph unless also called at runtime
(VC-012, VC-017).

The [loop optimizer](../../core/design/loop-optimizer.md#reading-a-lane-schedule)
can prove that several fixed rows fit, use a view length as a stream origin,
and simplify zero tests and comparisons whose answers survive narrowing.
A checked floating-point conversion still preserves the writes and effects
that precede refusal. Existing callers, native signatures and scalar results
are unchanged (VC-003, VC-013, VC-014, VC-016).

## Draft 473 / contract 486 — Family defaults and shared collection algorithms

A [declaration family](../../surface/spec/SPEC.md#expand-declarations-at-compile-time)
can give trailing arguments defaults that refer to earlier arguments.
For `family Step(name, amount=1)`, `instantiate Step(one)` supplies
`1`. The expanded code passes the usual type and ownership checks
(VC-001, VC-004, VC-015).

- A [slot pool](../../core/std/linked-list.md#reuse-stable-row-ids)
  can initialize an owned record with `instantiate SlotPool Row u8 slot (new_row()?)`.
  It constructs each new row once. Recycling an ID preserves its payload.
- [Indexed heaps](../../core/std/README.md#walk-an-indexed-heap) can use
  `ClimbHeap` and `DescendHeap` with a zero- or one-based root. The
  caller chooses the key, tie rule and updates for each step.
- [Halfword conversion](../../core/std/primitives.md#convert-numeric-encodings)
  can split consecutive rows of paired F16 values in one call. The native
  Arm provider preserves floating-point controls and status (VC-013).

Three independent options shorten host code without changing exported
C signatures (VC-005, VC-012, VC-013).

- Set `members = "source"` in the declaring package's `[native]`
  section for source field names. Update callers that used numbered
  or qualified names when you opt in.
- Define [`VIVE_CPP_NAMES`](../../core/design/packages.md#use-source-names-in-c)
  to name existing types and generate scoped enums in C++17 and later.
  Keep a hand-written enum wherever its C++ identity is part of an ABI.
- With `VIVE_CPP_SPANS` in C++20, [`vive::borrowed::bytes`](../../core/design/packages.md#pass-borrowed-ranges-from-c20)
  lends the bytes of a contiguous range and preserves element constness.

A [computed table](../../core/design/packages.md#tabulate-an-indexed-value)
stays with its provider. Editing an imported worker can reuse that data.
A helper needed only to initialize the table does not enter the runtime
call graph (VC-012, VC-017).

The [loop optimizer](../../core/design/loop-optimizer.md) carries bounds
through successful integer casts, narrows signed shifts and checks
integer operands before executing groups of floating-point divisions.
On short rows it can use earlier checked field accesses to prove that
both rows fit. Shifted overlaps and refusals preserve source order
(VC-001, VC-003, VC-014).

No migration is required with the default package settings.

## Draft 472 / contract 485 — Guard an update and share a buffer

In `count += active => amount`, the test comes first. If it is false,
the program skips both the destination and the value. The same rule
applies to an indexed write such as `cells[i] = ready => value`.
An indented list of rules uses the first match. In a logical body you
can now wrap a long argument list or nested expression inside parentheses
without ending the statement (VC-002, VC-003).

- In `codes: Fault * Color Status`, all three families supply relative
  names. The two after `*` also supply bare names.
- A floating table or code column can contain an exact ratio such as
  `1/3`. The compiler rounds it once to the column's declared precision
  (VC-001).
- A package or feature can list `sources` in a multiline TOML string.
  An export group can do the same for `procedures`. The order is
  significant. Keep using an array for paths that contain spaces (VC-012).

[Reserve a sparse index](../../core/design/packages.md) with
`items.state_reserve_index(key)?` before acquiring an owner.
An overflow or allocation refusal leaves all residents in place.
For a [dense sequence](../../core/std/owned-vector.md) use
`rows.vector_resize_to(stop, seed)?` to preserve the prefix at the new
length. A small buffer can replace all its rows with `small_assign`
or `small_fill` and reuse its allocation (VC-004, VC-007).

The [loop optimizer](../../core/design/loop-optimizer.md) can preflight
an integer input to a binary64 division before changing any floating-point
flags. A failed preflight runs the original operations in order.
A computed table whose guard rejects every index past the last row
can omit the fallback body. These changes preserve checked refusal
and the visible prefix of writes (VC-003, VC-013, VC-014).

A call expecting `T[]` can take a buffer such as `bank.rows` directly.
It borrows the same elements as `bank.rows[..]`. The length is read
before evaluating the next argument. The checker rejects conflicting loans
and references that would outlive the temporary slice (VC-005). In a frame, `select.nz step reverse back front` selects
between two live words. It uses `back` when `reverse` is nonzero
(VC-002).

For a fixed record stride the bounds test covers the last field,
so the final record needs no trailing padding. A wrapping loop can
pack or unpack consecutive fields of a little-endian word. A signed
32-bit magnitude and sign can lower to one rounded conversion. Direct
packed maps write two consecutive spans in order (VC-013, VC-014).

The [call summary](../../core/design/value-transport-plan.md) records
which shared inputs a worker indexes. While preparing a read-only call,
a caller can lend such an input directly when the intervening operations
only initialize fresh local places. For a mutable source read only
through scalar fields, the caller keeps the copy so the native compiler
can replace it with the fields the callee uses (VC-005, VC-012).

The [native integer row library](../../core/std/primitives.md) can
round and saturate a dense binary32 row in the caller’s rounding mode
on little-endian Arm. The provider keeps the scalar order when a trap
can interrupt the row. Explicit rounding remains portable (VC-001, VC-013).

The checker updates only the affected slot and loan parents on a
single-successor write. The package planner reuses its dependency
maps, worker lists and dictionaries as they grow (VC-019).
Existing public layouts and native signatures are unchanged.

## Draft 471 / contract 484 — Share record names, conditional rules and matrix traversals

Write `condition => result` to return when a condition holds. For
example, `byte == 110 => 10` in the
[JSON decoder](../../core/std/json.vive) returns a newline for the
escape `n`. Under a destination followed by `=`, the first matching
rule instead assigns its result and continues. A final `_ =>` row can
supply a default. Only the selected row evaluates the destination and
value. Without a match, an existing value is unchanged and a vacant
destination stays vacant (VC-002, VC-003, VC-004).

A logical record can declare integer defaults for a field or group of
fields. In `struct Span first:word stride:word=1 count:word`,
`Span(start, count: n)` uses a unit stride. Each default must fit
the field. With `Span(..)`, a visible name takes precedence over
the default. Package headers carry defaults so an edit can rebuild
callers (VC-001, VC-005, VC-012).

Declare `namespace types Lane` once to write `Packet` throughout
the file and publish the type as `LanePacket`. When a header opens
a record, explicit names take precedence. An indexed edit of one field
can access disjoint siblings by path or opened name (VC-005). A call
with a window argument can refuse before entry or return a declared
partial result. Its unnamed, forgettable results are vacant on both
refusal paths.

The [packed cell selector](../../core/std/byte_layouts.vive)
`LECellWhere` accepts a static predicate over the layout, width and
mask. The compiler emits branches only for supported widths. The
selector evaluates the runtime width once.

[Segments](../../core/std/segments.vive) supplies `Offsets`,
`OffsetsFrom` and `Grid` for strided and row-major visits.
[Column folds](../../core/std/README.md#fold-columns-of-a-byte-matrix)
copy the first row and apply the update in row order. The optimizer
can keep independent floating-point columns in registers when a
final pass normalizes their NaNs. It can also scan runs of equal
bytes, fill uniform cells and specialize strided word reductions for
adjacent cells. Each keeps the observable prefix on refusal
(VC-002, VC-003, VC-014).

Package builds can omit an unreachable worker. A packed library
retains its workers for future callers. In a [source edit comparison](../../surface/EDITING.md),
`--allow-local-renaming` compares private locals by position and type
in logical bodies without authored labels. Public names, captures
and entry and exit contracts keep their identity.

The numeric runtime keeps a narrow signed magnitude representable
even for the most negative input. See the [proof and lowering
guide](../../core/design/loop-optimizer.md) for the applicable
integer widths and floating-point conditions (VC-013).

Existing record layouts and native signatures are unchanged. Rename
a foreign C provider if its symbol is `vv_byte_mismatch`,
`vv_byte_word_mismatch`, `vv_fill_uniform` or `vv_fill_ends`.
The compiler now uses these names in the native runtime.

## Draft 470 / contract 483 — Share procedure inputs and edit a stored result in place

An input-only signature can appear more than once in a header.
Write `..before:Span ..after:Span` to name two sets of inputs.
A loan such as `Cursor@data` refers to its own group's `data`.
A result can specify `Cursor@after.data`. Forward either group
by name, including to a local function. An interface or dynamic
protocol can declare the common inputs of its methods once. Each
input keeps its ordinary position, type and permissions in Core
and at the native call boundary (VC-004, VC-005, VC-011, VC-012).

The [page log](../../core/examples/page_log.vive) uses an indexed
edit to lend one row to its body. The index is evaluated once.
Completed edits survive refusal. A final `..` on a propagated
call can bind multiple named results directly to visible fields.
Explicit assignments can mix locals and nested fields. Refusal
publishes only the declared failure outputs (VC-003, VC-005, VC-014).

The statements `used++` and `used--` increment or decrement a place
under the current arithmetic mode. Write `peak .= max(current)` to
pass the old value first and store the result on success. An index is evaluated
once. The final line of a function with one anonymous result may be a
call that supplies that result. An anonymous result receives a value
only on success. Bind a partial result by name to use it on refusal.
A bare `..` can supply a declared
default when an input has no visible place. A visible place must still
be live and have the required type (VC-002, VC-005).

Integer subscripts can be signed. A negative coordinate refuses
after evaluation in the original type. Calls to built-in `min`
and `max` accept more than two operands and combine them from the
left. Byte columns can assemble a label from literals and its
member name. `defaults ..Family args wrapping` instantiates the
family and sets arithmetic for subsequent declarations. Earlier
definitions keep their own arithmetic (VC-001, VC-002, VC-015).

The [strided range](../../core/std/strided_range.vive) counts
distinct slots visited by a run in constant time. [BitmapMark](../../core/std/bitmap.vive)
lets the caller inspect the previous bit before publishing a write.
[Fill and FillRange](../../core/std/borrowed-iteration.md#fill-cells-in-order)
preserve earlier writes if a later position refuses. `Append` advances
a prefix's count after it stores the next element. `BitmapAssign`
offers the same ordering for a range of bits. `BitmapHas` checks the
ends before the interior. [Word masks](../../core/std/bit_indices.vive)
distinguish a count from a wrapping bit position. The
[`byte_words` module](../../core/std/byte_words.vive) provides padded
reads and the identity map. If a package calls `bytes_at` or a scalar
codec through an indirect import such as `os`, include `byte_io` in
its standard modules. Direct `byte_io` imports still work (VC-014).

[FoldRows](../../core/std/README.md#reduce-several-rows-together)
updates one named accumulator per source in a single traversal.
`RowSums` starts each sum with the sample at offset zero. Use an
explicit seed for a range that can be empty.

Packed integer loops can narrow an intermediate whose high bits
have no observable use. Independent ordered sums seeded from their
first samples can skip a prefix of positive zeros. Other inputs,
including negative zeros, still go through the ordered calculation
(VC-014, VC-016).

In a [package loop report](../../core/design/packages.md),
`separateCalls` identifies external calls covered by a file or worker
selector in `native.separate`. It can explain why a small helper in
another file remains a call.

Existing positional calls require no migration. A visible signature
takes precedence over a record of the same name in `..name:Type`.
To open the record explicitly, write `name(..):Type`.

## Draft 469 / contract 482 — Derive record layouts and lookups from a shared schema

Write `struct Pixel ..Fields:u8` to take field names in order from
a codes group or the first column of a static table. With
`static table Masks =`, you can compute a second table from those same
rows. The [pixel example](../../core/examples/byte_pixels.vive) uses
one schema for both directions of a codec. Reordering the rows also
changes the field order in C and C++ (VC-007 and VC-012).

A typed column such as `flags:u16<Event.mask>=0` treats a member
name as a bit position and zero as the empty mask. The ordinary
member and storage-width checks still apply (VC-001).

A library can re-export declaration families and fragments with
`pub imports`. Local and direct definitions take precedence. If public
imports expose different definitions with the same name, import the
intended provider directly. The [Philox block](../../core/std/philox_block.vive)
is available alone and through the full library (VC-011 and VC-012).

Shared native workers and inline C++ calls can use one immutable table.
Outside the table, a call follows the checked body. The compiler can
omit that body when it proves each missing input refuses without
effects. Regenerate inline headers and link them with their companion
library (VC-003 and VC-013).

A positional call can widen a named, read-only integer input to a
parameter that admits its entire range. It reads the name after the
computed inputs finish. Arithmetic still runs at its original width.
An integer byte store also accepts a completed value that can widen
to a word. It still refuses values too wide for the layout
(VC-001, VC-002 and VC-015).

Loop planning can share scaled indices, take a complete small group
in one step, use bounded table lookups and run independent ordered
sums together. Each sum can occupy a local array cell and read a
separate part of one view. The original observation and failure order applies
(VC-014 and VC-016).

## Draft 468 / contract 481 — Compare records and filter visits to borrowed storage

In a framed procedure, `a == b` and `a != b` can compare complete
records of the same type. Each operand is evaluated once. Vive
borrows stored values and stops at the first differing field. This
also works with nested fields, type arguments and indexed records.
Use a named comparison if only some fields matter.

Append `where condition` to a traversal to select rows after their
index and items are bound. The [job scan](../../core/examples/collect_once.vive)
uses both features and [bitmap operations](../../core/std/primitives.md)
over caller-owned words. With `place`, a row can skip a destination
that neither the condition nor the body uses. A `set` binding assigns
the item before the condition runs (VC-004, VC-005 and VC-007).

Import [`slice_compare`](../../core/std/README.md#compare-borrowed-collections)
for `slice_equal` and `slice_is_sorted`. Both queries are also available
through `slice_match`. Whole-slice equality shares a traversal with
prefix and suffix matching. Equality needs a structural key. Sorting
can use a separate field order (VC-005 and VC-007).

An `expand` call inside an [assembly fragment](../../core/tools/native.md)
sees the enclosing template arguments. The instructions themselves
remain literal unless they request substitution (VC-016).

These rules lower to existing Core operations. Existing call signatures
and native bindings need no changes.

## Draft 467 / contract 480 — Add rows of floating-point values in a specified order

Use [`f32_add_flushed_inputs`](../../core/std/flushed_f32.vive) when
subnormal inputs to a binary32 sum should act as signed zeros. The
calling thread supplies the rounding mode and decides how to handle
subnormal results. Existing arithmetic keeps its original rules.

[`FlushedAddRows`](../../core/design/packages.md#flush-subnormal-operands-in-a-separately-rounded-product-and-sum)
supplies that addition to a kernel over one source and one editable
destination. The kernel chooses the order and grouping. If the host
cannot supply the mode, Vive uses the software addition. Once the
kernel runs, even a refused write ends the operation. Previous writes
remain visible. [Worked pair sums](../../core/tests/integration/packages/ambient/client.vive)
show how to supply the kernel and its stride (VC-004, VC-005, VC-013 and VC-016).

For a loop reading every field of a packed record, the compiler can
load adjacent records together and put each column in its own lanes.
This preserves the original arithmetic order. Incomplete records,
overlaps and short inputs still use the existing access rules.
[Packed field examples](../../core/tests/integration/typed_lanes/maps.vive)
cover mixed byte order. Existing callers need no changes.

## Draft 466 / contract 479 — Share collection algorithms and type their inputs

### Update vector calls

Remove `edit` from lengths and indices in `vector_shrink_to`, `vector_truncate`,
`vector_remove`, `vector_swap_remove`, `vector_exchange` and `vector_swap`.
A length or an index can be an expression. Keep `edit` on the vector and
on the item in `vector_exchange(edit values, i + 1, edit item)?`.
The [vector guide](../../core/std/owned-vector.md#choose-an-edit) lists
what stays live on success and refusal (VC-003, VC-004 and VC-011).

### Use each input’s type

A call can fill several inputs with `..0`. Each formal determines its own
zero, including a fresh empty owner. A conditional such as
`if enabled then 255 else 0` uses the destination’s integer type. A generic
call can learn that type from another input or its result. Both literals
must fit. Only the chosen arm runs (VC-001 and VC-002).

A place named `owner` can call a library method such as
`owner.state_install(42)?`. A full instruction name such as `owner.grow`
still takes its explicit storage operands. To defer constructing a value,
use `expand EnsureState state (make()?)`. With an unmarked template
parameter the code runs at each use. A parameter declared with `:expr`
evaluates once at entry. See [template arguments](../../surface/SYNTAX.md#forward-template-arguments).

### Traverse several collections together

`for x y place z in left right dst` takes its count from `left`. It reads
`x` and `y` in order. Access to `z` happens where the body uses it.
Earlier stores survive a later refusal. Each collection can select its
own packed layout, as in `for x place y in a.u16le b.u32be`. Use
`over start..end` for another range. [Chunks](../../core/std/borrowed-iteration.md#compare-aligned-chunks)
include the final partial group without rounding up the length.
An indexed loan can stay live while a later input edits a separate scalar
field in the same record. The original index still selects the row
(VC-005, VC-014 and VC-015).

### Use expressions and loans in a complete call frame

In `if try quote &prices[i] ..`, the shared loan is acquired before
the callee can edit `i`. A read-only scalar can be a calculation, as
in `if try vector_swap(edit values, i, i + 7)`. Each expression is
evaluated in order. A bare name denotes its place at dispatch. A
failed operand follows the enclosing failure path. A refusal after
dispatch takes the call's refusal branch (VC-004 and VC-005).

### Select the stored fields of a child

Use `bounds(*):Span` to select all direct fields of `Span`, including
when you pass `..page` to another procedure. An explicit list such as
`bounds(start limit):Span` keeps the public selection fixed. Each name
must be unique in the parent and keeps its original access permissions
(VC-001 and VC-005).

### Compute a table from a function

Put `tabulate Family.len` at the beginning of a procedure that
returns a fresh integer, boolean, record or array. The compiler runs
it once at each ordinal, including checked helpers from other modules,
and reads the result from a constant array. Outside that range,
the original body still runs. Archives include the checked helper
definitions needed to rebuild the table. [Example](../../core/design/packages.md#tabulate-an-indexed-value)
(VC-016)

### Reuse storage and numeric operations

- [Hash map lookups](../../core/std/map.md) can return a copy or a loan.
  Use `map_copy` for a copyable payload and `map_get` to borrow it.
- A [byte set](../../core/std/byte_set.vive) can represent repeated offsets
  and test intervals that wrap around zero.
- [Numeric keys](../../core/std/primitives.md#find-the-smallest-or-largest-number-in-a-sequence)
  let a single integer reduction handle NaNs and signed zeros.
- The [CPython bindings](../../core/packages/cpython/README.md) keep a
  reference live through a block and release it on either exit.
  `Hold` takes an owned handle. `Adopt` takes a new raw reference.

To see which specialized procedures and argument modes these operations
use, run `vive package calls PROJECT --entry MODULE.PROC`. The
[package guide](../../core/design/packages.md) explains the output.

### Lend several inputs to a C callback

A scoped driver can name its first inputs in `via add_weight(weights, dst)`.
C passes a single opaque context back to the handler. Every captured
view retains its original storage on success and refusal. Writing
through a view requires edit access from the driver. See the [weighted
scanner and its proof coverage](../../core/tests/integration/foreign_callback/README.md)
and [separately rounded product and sum](../../core/design/packages.md#flush-subnormal-operands-in-a-separately-rounded-product-and-sum)
for two uses (VC-005, VC-013 and VC-016). The floating-point row driver,
like its scalar operations, has no grant to run in a parallel worker.

An entry that needs a cancellation mask can share a prepared frame.
Its executor restores the caller's state after publishing its results.
Protected C++ call operators allow cancellation to unwind the stack
on platforms that deliver it that way. See the [package guide](../../core/design/packages.md).

## Draft 465 / contract 478 — Reuse input declarations and byte windows

### Keep the value from each argument's turn

Given `type Tick = word`, `sum(n, advance(edit n)?)?` passes the old
`n` as its first argument. The rule also covers boolean aliases and generic
inputs. Saving a generic input across a declared edit to the same place requires a copy.
Such a call now rejects a noncopyable type. An unrelated borrowed
owner can stay in place. Earlier compilers could pass the edited value
and the framed proof reader could miss the error. To pass the new
value, finish the edit in one statement and call `sum` in the next.
[Call evaluation](../../surface/SYNTAX.md#read-both-exits-of-a-procedure)
and [regressions](../../core/tests/integration/source_forms/logical_calls.py)
cover both exits (VC-001, VC-002, VC-003 and VC-015).

A boolean success result can supply a word, including through
transparent aliases. The consumer converts it to zero or one after
the call returns.

A call can introduce a result inside a loop. Each visit to
`if try read_small(i, part)` starts with `part` vacant. The callee
determines which exits have a value. A variable that already exists
keeps its ordinary vacancy and ownership obligations (VC-003 and VC-004).

### Borrow a named input

With `signature edit: meter(value):Meter`, write
`fn inspect &meter => value` to borrow the selected field for reading.
A name following `&meter` keeps its own declared mode. The full form
`meter(value):&Meter` still works. [Shared signatures](../../surface/SYNTAX.md#share-a-signature-across-procedures)
describe the type and access rules (VC-005 and VC-007).

### Set a default type and arithmetic policy together

`defaults word wrapping` sets the type of unannotated places and
the arithmetic policy for the following declarations. Replace
`word` with a type name or use `checked` for arithmetic that can
refuse. The optional `ambient` suffix selects the caller's
floating-point settings. A later `places:` or `arithmetic` directive
changes only its own setting.

### Name a collection element in a loop

Use `for place job in jobs` to read or edit each element in its
original storage. `for i, place job(ticks) in jobs` also names the
iteration index and opens the `ticks` field. Assigning to `i` cannot
redirect the place. Bounds and permissions are checked at each use,
so an iteration that skips an access need not read the element.
A byte view uses the type of its indexed expression for method
lookup, including when you name the cell with `place` outside a
loop (VC-003, VC-007 and VC-014).

### Copy and edit checked storage

[Copy a byte window](../../core/std/primitives.md#copy-a-byte-window)
with `byte_copy_range(src, edit dst, read, write, count)?`. For
overlapping windows in a single view, use `byte_move`. An invalid
range leaves the destination unchanged, including when a zero count
starts beyond the end.

[Packed layouts](../../core/std/primitives.md#index-whole-cells) let
a reader use `packet.data.BE24` whether `data` is a fixed array, a
buffer or a borrowed view of octets. Indexed records can read
and update packed cells inside a fixed octet array. This preserves the backing
storage and the permission to edit. Asking for a constant stride
still checks the selected window and runs any calls in its
coordinates.

In `rows[pos][next(edit pos)?]`, Vive selects the row before evaluating
the inner index. The compiler can keep a loan to the row when the only
edits are to distinct scalar inputs. This avoids an array copy and allows
rows with move-only contents. A missing row skips the call. A subscript
that can change the selected storage still needs its earlier value.
This includes writes through an exclusive view, even when the called
procedure keeps the view itself unchanged.

For a nested indexed assignment, the framed reader can now check each
array, cell, sparse row and buffer along the path. On refusal, already
evaluated edits survive and unrelated storage stays intact. See
[proof coverage](../../core/design/checked-declarations.md#check-proof-coverage)
(VC-003, VC-005, VC-007 and VC-015).

### Update a single map entry

[Import `owned_map_storage`](../../core/std/owned-collections.md#use-a-hash-map)
to edit a value in its bucket with `map_edit`. The smaller import
selects the same handler on a hit and preserves writes if the
handler refuses. `owned_map_core` still includes this interface.

### Reserve a batch of stable IDs

Use `rows.slot_extent(count)?` to compute how much capacity a
[slot pool](../../core/std/linked-list.md) needs before starting a
batch. The first reservation includes the free-list head. An
overflow refuses before any state changes.

### Lend floating-point controls to a callback

Use `extern c noescape ambient ... via handler` for a synchronous
callback that must use the provider's rounding or subnormal mode.
The callback must stay on the calling thread. Admission follows the
selected method implementations and rejects strict arithmetic or
calls that can change the controls. The surrounding strict caller
recovers its controls and keeps accrued flags, even on refusal.
The C signature stays the same (VC-013 and VC-016).
[Example and C provider](../../core/tests/integration/foreign_callback/README.md)

### Compiler and native placement

On x86-64 a protected callback only enters the repair routine if the
host changes a floating-point control. The caller retains the exception
flags raised during the callback.

The optimizer can reuse a bound on a divided index across a control-flow join. The C
emitter evaluates wrapping arithmetic in an unsigned carrier wide
enough for both the result and C's integer promotions. The change
preserves the declared width and all checked exits (VC-001 and VC-016).

When deciding which helpers to import, the [package planner](../../core/design/packages.md)
treats a scalar result initialized from an unchanged input in the
entry block as a copy. A branch that selects a result still contributes
to the estimated cost. This keeps small loop helpers visible when
a caller omits an unnecessary local.

A small scalar check can also share its caller's native unit when
it keeps all inputs on both outcomes and writes fresh results only
on success. The C compiler can see the check at the call site while
Vive keeps the two exits intact.

Typed unsigned comparisons, shifts and wrapping arithmetic can use
the same [running minimum or maximum](../../core/design/loop-optimizer.md#save-every-running-minimum-or-maximum)
as word operations. The checked loop handles overlapping inputs,
a possible narrowing failure and the final incomplete group.

The compiler indexes argument uses once for shared read-only checks
and traces memory effects back to their inputs. It prepares the
required state of each parameter once per exit. SSA reuses names
for unchanged values on a chain of calls or at a shared exit. The
[wide-call study](../../benchmarks/studies/core/compiler_exports/README.md#wide-calls)
measures these costs at admission and after a private edit.

## Draft 464 / contract 477 — Choose a width and reuse the algorithm

### Keep the intended arithmetic

When every value of an integer type fits the receiver, a completed
calculation can widen on assignment, return, or use as an argument
or index. With a byte `i` equal to 255, `rows[i + 1]` refuses,
`rows[i +% 1]` selects row zero, and `rows[word(i) + 1]` requests
row 256. Keep a cast before an operation when it should change the
operation's width. Edits and loans still refer to the original place.
The [coverage example](../../core/design/checked-declarations.md#check-proof-coverage)
checks these distinctions (VC-001, VC-002, VC-003 and VC-015).

A nested read can load one field even when an inner index contains
several numeric conversions. The compiler saves the parent’s value if
an edit can change it before the read. [Examples for typed views](../../core/tests/integration/object_views/README.md)
show how this differs from lending a sequence to a call (VC-005 and VC-007).

[Name a layout](../../core/std/primitives.md#index-whole-cells) when
the index counts complete values. `buf.LE32[i]` reads four bytes
starting at byte `4 * i`. The explicit `buf.u32le[at]` still counts
bytes. A named layout uses the receiver's edit permission and checks
the entire cell even when arithmetic in the procedure wraps (VC-005
and VC-007).

### Forward selected fields to a function or constructor

Given `struct Page bounds(start limit):Span tag:u8`, a call to
`resize(..page)` can supply `page.bounds.limit` by name. The stored
fields of `Page` are still `bounds` and `tag`.

**Source change.** If the caller also has a different place named
`limit`, `resize(..page ..)` is now ambiguous. Use
`resize(..page .., limit: limit)` to keep the local or
`resize(..page .., limit: page.limit)` to use the nested field.
This rule also covers record constructors. Existing direct fields keep
precedence. [Forwarding](../../surface/SYNTAX.md#forward-arguments-by-name)
does not change binary layouts, declaration order or mode requirements.

[A signature](../../surface/SYNTAX.md#share-a-signature-across-procedures)
can open fields of a selected row. For example, with
`signature edit: cells[row](low):Cell[2]` the body of
`fn clear cells, row:word` can set `low = 0`. The caller lends the
whole array. The body saves `row` once on entry, then checks the
selected place at each read or write. This also lets a procedure
populate a vacant slot before reading it.

### Share a calculation or an edit

- [Type a fragment input](../../surface/SYNTAX.md#capture-a-value-in-a-fragment)
  to choose the width inside its body. `:expr` keeps the inferred type.
  Both evaluate once, in argument order, before the body runs.
- [Select fields through indexed places](../../surface/SYNTAX.md#visit-and-copy-record-fields)
  in static rows. Each use evaluates the subscript at its own position.
  Use `local hi mid` for private places or loop indices. An argument or
  block from the caller keeps its original bindings. Use `local {hi}`
  when only marked occurrences should name the private place.
- [Construct a filled vector](../../core/std/owned-vector.md) with
  `vector_filled(n, seed)?`. Use `rows.vector_grow_to(n, seed)?` to
  grow to a known size. Existing items and spare capacity survive a
  shorter request. `vector_extend_to` uses only reserved storage.
- [Keep one row inline](../../core/std/owned-vector.md#build-a-short-output),
  reserve space for larger outputs, and lend the live prefix for reading
  or editing. If allocation fails, the previous rows remain available.
- [Use compact identifiers](../../core/std/linked-list.md#keep-several-orders-over-the-same-rows)
  with `SlotOrderOf<Id>` and `SlotLinkOf<Id>`. The word-sized
  structs retain their C names. Use `JoinSlots` for a missing neighbor.
  Append and unlink refuse ID zero even in wrapping arithmetic.
- [Recycle row IDs](../../core/std/linked-list.md#reuse-stable-row-ids)
  with `SlotPool Entry Id Prefix`. Prepare rows before a fallible edit,
  then claim them in order. A recycled ID retains its payload and can
  refer to a new item. Lend `rows[1..]` to use the same IDs in a slot order.
- [Sort plain rows or row IDs](../../core/std/README.md#sort-rows-or-indices-by-one-or-more-keys)
  with one or more integer keys. Equal keys keep their input order.
  The caller supplies both the data and the scratch space.
- [Collect C++ results](../../core/design/packages.md#collect-results-in-c20)
  directly into one tuple. Floating-point bits and borrowed addresses
  retain their representations. The C calling convention is unchanged.

These interfaces follow the existing rules for evaluation, custody,
libraries, host calls and traversal (VC-002, VC-004, VC-005, VC-011,
VC-012, VC-013 and VC-014).

### Keep small field calculations with their callers

The [package planner](../../core/design/packages.md) can import
a small integer function that reads one or more fields of a retained
record argument. This applies to both values and references.
It counts the calculations and comparisons on the longest path. A
word literal contributes an operand, even when it has a local name.
[Rebuild tests](../../core/tests/integration/packages/edit_plans.py)
exercise changes in both directions across that budget.

The [loop optimizer](../../core/design/loop-optimizer.md) can check a
contiguous run of cells that starts inside a larger row. The same proof
used to check its bounds can establish that a scaled offset fits at the
multiplication or addition. Run `vive loops` with `--json` to see each
decision and the address that justifies it. The optimizer and validator
also share the 0–64 bound on leading and trailing zero counts. They preserve a comparison
across a condition that selects one of two constants. In a packed
map, it can reuse the largest of the binary32 exponents the source
already computes to detect infinite values and NaNs. When a group
needs scalar execution, it still preserves the order of writes and
effects.

A comparison can transfer an upper bound from one word to another
on the selected edge. When both paths preserve that bound, the
planner can skip a loop version whose only job would be to check a
scaled index. For a loop that [writes every running minimum or
maximum](../../core/design/loop-optimizer.md#save-every-running-minimum-or-maximum),
the native compiler can combine adjacent keys in groups. It uses
the original loop for an overlap or an incomplete group. The public
calling convention and refusal rules stay the same.

## Draft 463 / contract 476 — Share algorithms across layouts and host types

### Rebuild layout-dependent providers

[Repack older libraries](../../core/design/packages.md#what-a-library-publishes)
that compare a generic size, alignment or view stride. The checker
keeps each provisional value separate until the type is known.
A provider built by an earlier compiler can already contain the wrong
comparison. Its consumers keep the same names, signatures and layouts
(VC-001, VC-012 and VC-015).

A declaration loop restores the arithmetic mode in force at its
start. If later declarations relied on a literal loop changing that
mode, repeat the `arithmetic` directive after the loop (VC-001).

### Define the choices once

- [Select a subset of a catalog](../../surface/SYNTAX.md#derive-a-catalog)
  with `static if`, `static else` and `static let`. Read named
  codes, masks and unsigned columns. Use `nameof` to bind a member
  spelling from its tag. Selection happens before numbering.
- [Instantiate a family](../../surface/SYNTAX.md#share-rows-in-static-loops)
  for just the selected rows. A declaration can supply computed
  arguments to its nested declarations and instances. The
  [row conversions](../../core/std/float16_rows_api.vive) generate
  one worker per policy and call it directly when the policy is known.
- [Test a column](../../surface/SYNTAX.md#test-several-inputs) with
  receiver methods or a named comparison bound. `all` and `any`
  stop at the first deciding value. Each call precedes its comparison,
  so subsequent reads see its edits. Unvisited calls cannot refuse.

The shared evaluation, outcome and translation rules apply
(VC-002, VC-003 and VC-015). The lookup worker for a named catalog
can select a candidate by length and bytes. It still compares the
entire spelling before accepting it (VC-012, VC-013 and VC-019).

### Use a library algorithm

- [Fill a reserved range](../../core/std/owned-vector.md#append-or-overwrite-a-range).
  A write can overwrite initialized items and extend the same vector.
  A gap, overflow or capacity refusal leaves the vector unchanged.
- [Order stable rows](../../core/std/linked-list.md#keep-several-orders-over-the-same-rows)
  without allocating nodes. Each order has its own pair of links.
- [Test or count visits to a modular interval](../../core/std/primitives.md#compute-with-words)
  with `residue_count` or `residue_any`. The two queries share a
  logarithmic algorithm and refuse a zero modulus.

These operations use ordinary storage, checked access and traversal
(VC-004, VC-005, VC-011 and VC-014).

If you call [`PackedCells`](../../core/std/strided_range.vive) directly,
replace `UnitStep` with the constant input width in bytes and
`ZeroStep` with `0`. The conversion entry points are unchanged.

### Choose when a field is borrowed

In a typed view, [`edit rows[i].data[..]`](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields)
lends a fixed array at its original address. The projection is checked
when its argument is evaluated. Writes through that loan are visible
even on a fault. To keep the resident snapshot and discard its edits
on fault, pass `edit rows[i].data` without `[..]` (VC-002, VC-003,
VC-005, VC-006 and VC-015).

For `rows[i].data[j] = value` in an inline array, the ordinary field
update borrows the row after evaluating the coordinates and value.
This preserves intervening edits while avoiding a row copy. The
[example](../../core/tests/integration/objects/storage.vive) edits a
sibling in both indices and the value.

### Collect typed values and loans in C++

A [C++ slice that lends a result](../../core/design/packages.md#pass-borrowed-ranges-from-c20)
now rejects temporary owning inputs. Name the container and keep
its storage stable until the last use of the loan. The C ABI and
storage layout stay the same (VC-005, VC-012 and VC-013).

For C++20 with `VIVE_CPP_SPANS`, call
[`get_if<Read>(values, …)`](../../core/design/packages.md#collect-results-in-c20)
to use C++ `float` and `double` for scalar `f32` and `f64` slots.
The tag preserves the bits and the order of every result. Existing
calls can keep passing unsigned words (VC-001 and VC-013).

## Draft 462 / contract 475 — Share typed algorithms and keep their effects visible

Source callers can keep their existing signatures. When a vendor
archive and another import supply different definitions of a shared
type, [repack the affected archives](../../core/design/packages.md#what-a-library-publishes)
with the same library sources before updating the dependency lock.

### Write a calculation once

- Use [ordered results](../../surface/SYNTAX.md#return-one-value) for
  an anonymous result with several cases. The first matching
  `predicate => value` row supplies the answer. End with the fallback.
- In [tuples](../../surface/SYNTAX.md#bind-and-return-several-results),
  `each [x y]` supplies the varying operands. Multiple columns pair
  their operands by position. The whole calculation runs once per
  destination in order. Tuple writes wait for every result. An edit
  inside the calculation is immediately visible.
- [`all` and `any`](../../surface/SYNTAX.md#test-several-inputs)
  test a column from left to right and stop when the answer is known.
  A `guard` with a named failure branch can test the column directly.
  Spaces still separate arguments when a substitution lengthens a name.
- A [generic call](../../surface/design/private-domain-generics.md#share-integer-arithmetic-in-logical-functions)
  can infer a literal’s type from another operand or the result.
  The chosen domain still checks the literal’s range. With unsigned
  inputs, `min` and `max` can write to a narrower integer destination
  when both inputs fit that type. A checked field initializer tests
  the selected result against the field’s range.
- In a function or assembly template, `static else` selects the other
  arm of a compile-time condition. A [named code](../../surface/SYNTAX.md#share-column-types-across-tables)
  can supply its own column, as in `Color::Blue.wire`. Projected
  code families expand member fragments before sorting and numbering.

These forms use the existing value, evaluation, outcome and translation
rules (VC-001, VC-002, VC-003 and VC-015).

### Share a library without exposing its implementation

- A file can [share a private layout or procedure with one sibling](../../surface/SYNTAX.md#share-private-operations-with-a-sibling).
  The sibling imports the defining module. Both declarations must come
  from the named files. Re-exports carry the defining procedure’s proof
  coverage (VC-007 and VC-012).
- A promise that an imported procedure cannot refuse extends through
  direct local calls that forward their only possible refusal. A fresh
  result can serve directly as an expression value if control cannot
  revisit the call. A refusal handler can run more than once.
- Smaller heap, deque and map modules contain the storage operations.
  [`WordSplat`](../../core/std/README.md) repeats a bit pattern at
  the width of a supplied integer type. [`wrapping_last_offset`](../../core/std/primitives.md)
  computes `(count - 1) * stride` modulo 2⁶⁴. Use [`Golden::Step`](../../core/std/README.md#mix-a-splitmix64-state-word)
  to advance a SplitMix64 state or multiply a Fibonacci hash.

### Compile and link

- For [C providers](../../core/design/packages.md#call-a-c-function-supplied-at-runtime),
  pass or return a public C product by value. A function pointer must
  use the generated type. C11 and C++ share one set of layout assertions.
- A trusted assembly template may declare [`operand rm`](../../core/tools/native.md)
  if the instruction accepts a word in a register or in memory. An
  input is sampled before any instruction changes the original bytes.
- A private worker can share an object with several callers if they
  all belong to that object. An addressable inline entry can include
  small scalar helpers that cannot refuse. Editing a helper refreshes
  the placement of affected callers.
- [`package emit`](../../core/design/packages.md) emits the objects
  needed by the exports, keeping workers that share a disposer together.
  A reused directory drops obsolete generated units that carry the
  compiler’s marker. Use the reported `units` list if the directory
  contains older unmarked files.
- If a private procedure borrows a slice element on just one path, its
  callers can pass an existing descriptor address through other workers.
  A caller that already holds the slice by value can keep that convention.
- Unmodified installations of the same released compiler can share a
  package cache. Native CPU flags limit object reuse to one boot session.

The [borrowed callback certificate](../../core/tests/integration/foreign_callback/README.md)
checks the slice descriptor passed by value inside the trampoline. The
[saved-result example](../../core/tests/integration/linked_calls/saved-result.vive)
uses an explicit move to exchange saved words. Direct construction
leaves the destination's stack in place.

Host admission and package boundaries still follow VC-013 and VC-017.

### Optimize loops and preserve arithmetic effects

A short helper can be included in a loop even if a primitive ambient
operation has no vector form. The loop planner keeps values needed
when a batch resumes. A comparison can select between pure branches
in a loop or helper. Guards apply only to the selected branch.

Independent accumulators can share one traversal without changing
the order of operations within each stream. Floating-point status
remains observable even if a value is overwritten or discarded, its
NaN is normalized or a test of its bits has a known result
(VC-014 and VC-016).

## Draft 461 / contract 474 — Share typed traversals and complete rows

Existing callers keep their signatures and return values.

### Write a family once

- Use [`static for`](../../surface/SYNTAX.md#share-rows-in-static-loops)
  to generate declarations or statements from a table, list or range.
  Inner names shadow outer bindings only inside the loop. Each declaration
  keeps its defining location.
- Use `static let` to compute a word while expanding a procedure.
  In `static if`, both arms must parse. A nonzero word selects the
  first arm. Only the selected arm is evaluated. Arithmetic stays checked
  unless the operator explicitly wraps.
- A row bound to a built-in scalar `T` can read `T.bit_width` and
  `T.max`. Use `.bits` for signed and floating endpoints. Type aliases
  and generic parameters resolve later.
- In [`expand` and `instantiate`](../../surface/SYNTAX.md#forward-template-arguments),
  `..` supplies the intervening names from the caller. Captures keep
  their scope and are evaluated once. In a bare call, put a spaced
  expression after `..` in parentheses.
- A complete positional row of a code family can override its defaults.
  Short rows keep their required cells and named overrides.
- An [`asm fragment`](../../core/tests/integration/native_assembly/lanes.vive)
  can select or repeat instruction rows using a range, list or named
  table. A parameter can supply the list or table. Unbound braces in an
  ordinary instruction stay literal. A marked instruction requires its
  placeholders to resolve. The assembly grant stays with the defining file.

### Keep calls and values short

- Write `x in lo..=hi` to include the upper bound. Both interval forms
  accept signed integers and evaluate the subject and endpoints in order.
- Use `.low`, `.high` and `.msb` on an indexed scalar. A record
  member with the same name takes precedence.
- In [`-> kind, width flags=0`](../../surface/SYNTAX.md#give-success-results-a-default),
  `return 5` yields `5 0 0`. The integer literal must fit every named
  result in the last group. Supply the whole group to override it. Bare
  returns, refusal and explicit fills keep their existing behavior.
- Use `.(x, y)` when the expected type is a two-element fixed array.
  The constructor requires one expression per element. A failing
  conversion stops at that element and leaves the destination intact.
- Tuple assignment can swap copyable records. All values are read before
  any write. A call can place matching results directly in distinct vacant
  outputs. It still publishes repeated destinations in order.
- An output can stay live across [a chain of direct calls](../../core/tests/integration/source_forms/propagate.vive)
  when the checker proves the calls cannot refuse. A fault still unwinds
  the frame.
- Use `pub import path.vive` or `pub imports one two` to share
  [namespace calls](../../surface/SYNTAX.md) through a module. Private
  fields and native grants remain with the defining file.
- The [source reader](../../core/Vive/Compiler/Correspondence/Framed/Addresses.lean)
  checks implicit loans at reference parameters and byte literals
  passed to a call. It preserves generic parameters until specialization.

### Reuse library code

- [Owned vectors](../../core/std/owned-vector.md#order-live-elements),
  borrowed slices and views share sorting and selection algorithms.
  Import `vector_sort` for sorting alone. An equal prefix sorts before a
  longer key. Comparisons compute their three-way result with two
  word-sized predicates. Order codes and hash streams are unchanged. Capacity and
  both shrink operations are available through `owned_vector` and
  `vector_transfer`.
- Use [`owned_map_core`](../../core/std/owned_map_core.vive) for ordinary
  hash maps. `owned_hash_map` also provides packed byte queries.
  [`ByteIndex`](../../core/std/map.md#assign-ordinals-to-borrowed-byte-strings)
  keeps one ordinal per spelling. Its builder consumes an initializer on
  successful insertion. A hit or refused append returns it to the caller.
- [`ByteTable<P>`](../../core/std/map.md#keep-keys-and-typed-payloads-in-encounter-order)
  owns the spelling and a typed payload. `byte_table_intern` keeps the
  first value, and `byte_table_put` replaces it. Use `byte_table_at` to
  borrow both fields, or `byte_table_finish` to release the lookup index
  and keep the ordered `BytePool<P>`.
- Use [`LECell`](../../core/std/primitives.md#generate-operations-on-little-endian-integers)
  to generate operations on a packed integer of a given byte width.
  Integer and half-precision row conversions share signed stride,
  capacity and broadcast handling. Contiguous BF16 rows expose the
  fixed input step to the native compiler. Byte translation shares one short
  lookup across block sizes. The [native transpose](../../core/std/native/transpose.vive)
  generates register exchanges for both Arm and x86 from the same layout.
  It can also pack byte planes into consecutive records or split short
  records back into planes.
- [CPython bindings](../../core/packages/cpython/README.md) can borrow
  exact byte strings and compact ASCII in place. `take_owner()` transfers
  the reference and empties the view. A code family can keep a tuple of
  names and return an owned reference by tag.

### Inspect generated code

- [Package planning](../../core/design/packages.md) accounts for the
  longest path and total size of a scalar helper, including the cost
  of passing word inputs by address. It can import short
  multi-result helpers and view-length predicates. Editing a shared
  specialization rebuilds each unit that imported its body.
  Under VC-017, a
  private worker that changes frame forwarding can keep its sole host
  when disposal and saved-stack requirements permit. The edit rebuilds
  that host and its dependents.
- The [loop optimizer](../../core/design/loop-optimizer.md) can use a
  literal from one call site, a private constant-index array cell or
  a proven separation between views. A cell borrow preserves unrelated
  view descriptors. It preserves live values on both
  exits and backedges. Shifted dependencies preserve source order.
- An in-bounds shift can carry displaced elements into the next cell and
  finish with one write to the carrier. The short loop budgets at least one
  address-sized word per step. Long runs retain the overlap-safe move.
  Incomplete runs keep the original sequence of exchanges.
- Literal results in a sparse match can include their default in the
  same table. The emitter can replace stored rows with unsigned arithmetic
  when it reproduces the entire table. The readers check bounds, holes,
  defaults and decoding.
- External calls still validate the ranges written before publication.
  [Strict arithmetic](../../core/design/ieee/README.md) preserves rounding
  and exception state across calls. An unmasked exception must leave
  earlier stores visible. Both ordinary and ambient computations keep
  their sticky flags when a later choice discards the value. A group can
  share captured inputs while the controls stay unchanged. A total map
  can finish the last few elements in order without repeating its bounds
  checks.
- Compare each compiler with its own standard library by passing
  [`--compiler-stdlib`](../../benchmarks/README.md#compare-alternatives)
  to the benchmark runner. Omit it for a comparison with fixed imports.

## Draft 460 / contract 473 — Share typed reductions, named data and native interfaces

Existing procedures keep their calling conventions. Three kinds
of callers may need to update their source.

- In a nested static loop, a column of the enclosing row takes
  precedence over a global collection of the same name. Rename
  the column if the loop should always select the global one.
- Direct readers of a [package interface](../../core/design/packages.md#what-a-library-publishes)
  should treat an absent optional slot field as `null`.
  The `signature` and `contract` commands keep their formats.
- `MapProjections` replaces the internal `BTreeProjections` and
  `IntoProjection` tables. Public collection operations retain
  their names, inputs and outputs.

### Write a declaration once

A [nested loop](../../core/design/packages.md#share-a-private-helper-across-modules)
such as `static for size in sizes` can select different widths
for each operation. In a [code table](../../core/design/packages.md#attach-attributes-to-named-codes),
`label:bytes=..` gives each entry its own name as a byte string.
An entry can override the default with `label: done` without
changing its name or integer code (VC-012, VC-013, VC-015).

`private ordered` declares the same helper as `private fn ordered`.
Keep `fn` before a name that might itself introduce a declaration.

An ordinary or `val` integer in a parenthesized signature can
have a literal default. A [positional caller](../../surface/SYNTAX.md#pass-positional-values)
may omit any suffix of defaulted inputs. Compiled package
interfaces preserve the defaults (VC-005, VC-012).

If `type Id<T> = T`, `Id<u8>` accepts the same literals as
`u8`. `Id<Row>` has the visible fields of `Row`, and
`Id<view<u8>>` supports indexing. An alias retains the defining
module’s visibility rules. Defaults must fit their resolved
type even when the caller supplies every argument. The compiler
indexes inputs once for both exits and the defaults.

A [dynamic receiver](../../surface/SYNTAX.md#share-a-signature-across-procedures)
can declare its methods inline. The interface and receiver
then have the same name. A method can omit `fn` when its own
name is unambiguous. Its receiver, modes and loans keep their
normal checks (VC-005, VC-012).

A nonempty integer or byte statement match can omit its final
default arm. An unmatched input continues after the match with
its places unchanged. Reads still require initialization on
every path. Variants and match expressions remain exhaustive.

### Use a C header directly

A [binding](../../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header)
can name scalar output pointers with `out:T*` and initialized
pointers with `inout:T*`. A second star returns an address.
`const T**` keeps the referent read-only. With `nonzero`, a
zero return takes the refusal exit. Ordinary outputs appear on
success in argument order after any return value. The independent
reader checks the two exits separately, including results carried
only on refusal (VC-005, VC-012, VC-016).

The optional [CPython library](../../core/packages/cpython/README.md)
can retain immutable Python storage and lend its bytes for the
lifetime of the view. It can copy a mutable byte array.
`py_adopt()` makes an empty owner. Passing a handle transfers
an existing Python reference.

### Reuse a library algorithm

- [Fold a typed view](../../core/std/README.md#reduce-a-view-to-one-value)
  with a two-argument operation. An empty view returns the seed.
  A refusal stops at the current item.
- [Read up to eight bytes](../../core/std/byte_io.vive) with
  zero padding. The [proof](../../proofs/lean/ViveProofs/Exports/BytePrefix.lean)
  covers every byte, empty and out-of-range requests, and both
  public C calling conventions.
- [Convert binary32 rows](../../core/std/primitives.md#convert-integer-and-binary32-rows)
  through binary64 to signed or unsigned integers. Use an
  explicit rounding direction or the host's floating-point
  environment, including its exception behavior.
- [Transpose byte matrices](../../core/std/README.md#transpose-strided-matrices-and-packed-panels)
  in tiles of 4, 8 or 16 columns. Short or overlapping output
  windows keep the original ordered traversal.
- Lists and deques share [consuming iteration](../../core/std/into_sequence.vive).
  Only the consuming iterators load the shared family.
  B-trees and hash maps share [key and value projections](../../core/std/map_projections.vive),
  including disposal of the companion and recovery of unused pairs.

### Preserve facts through calls and loops

[Optimizer changes](../../core/design/loop-optimizer.md) retain
bounds on both exits of nested calls and across backedges where
the bound stays unchanged. A worker with one calling context
can pass known inputs further down the chain. Equal shared leaf
arrays avoid an element-by-element comparison. Sibling branches
can reuse storage for the final condition after evaluating
their operands (VC-001, VC-014, VC-019).

An unsigned minimum or maximum can use the width of the loaded
values and combine the result with a wider seed. Selected views
can supply floating arithmetic when the NaN payload cannot
reach any store or live frame value. Overwriting one payload
leaves unrelated origins observable. The ordered fallback and
floating-point status are unchanged.

Rectangular loops can advance each view at its own byte stride.
The widest stream bounds the column arithmetic. Every row must
fit its descriptor. If two views might overlap, the compiler
checks their separation or uses the original ordered traversal.

Word bounds flow along feasible edges. A sole forward input
replaces its earlier contribution. In a grouped loop, clearing
bits below one threshold preserves a higher comparison on the
same masked word (VC-001, VC-014, VC-019).

Equality tests that choose several constant results can lower
to a single [table lookup](../../core/design/loop-optimizer.md).
Shared tails stay in the original control flow. The source and
C readers check every result and every gap, including a real
zero among missing keys (VC-001, VC-014, VC-019).

A literal match with consecutive keys rejects an out-of-range key
with one unsigned comparison. The integer conversion library uses
one table of policies for both its portable and native routines.
The library can convert an input shared by every cell just once.
The checked floating modes, order of partial writes and public
policy numbers stay the same (VC-012, VC-019).

The [loop planner](../../core/design/loop-optimizer.md) keeps scalar
loads between rows at their original positions. A failed load
preserves the preceding rows. It can also rotate a value through
a complete interval of a buffer or fixed array. An incomplete
interval retains the original exchanges through the first failing
index (VC-005, VC-014, VC-019).

In an affine loop, extent checks and ordinary reads now
use the same descriptor when the source is a borrowed owner.
The scalar traversal preserves earlier writes on refusal.
Floating-point status includes only completed work when a later
row fails (VC-005, VC-019).

`for value in src` now reads a word allocation or its shared
reference, including aliases. The allocation stays in place
(VC-005, VC-012).

For a small [separately compiled helper](../../core/design/packages.md),
the caller can make a fixed view length visible inside a loop.
The native compiler sees the actual length for each call. If
the maximum possible expansion exceeds the remaining budget,
the helper stays separate. The public interface stays the
same (VC-012, VC-019).

## Draft 459 / contract 472 — Compose typed views and share library calls

Existing procedures and native callers need no changes. If a package lock
names the SDK installation path, refresh it with `vive lock DIR`.

### Name repeated inputs, layouts and operations

- With `signature edit: table:Map`, a procedure can name `table`
  once in its inputs. An explicit type or passing mode overrides
  the default. Calls still show transfers and edits. The
  [editor](../../editors/vive/README.md) shows the effective type
  and which values each exit returns (VC-003–005).
- Write `count(.. limit: n)?` to fill the other inputs by name.
  Keep a comma between a bare `..` and a positional argument.
  [Grouped calls](../../surface/SYNTAX.md) accept simple ranges
  and named values. Mixed result lists preserve each operand across
  later edits. A procedure with one unnamed result can end in a
  value expression. An `else` can contain one statement on the
  same line. A call’s refusal edge remains separate (VC-002–005).
- A [static table](../../surface/SYNTAX.md) shares ordered rows
  between declarations and bodies. See [string search](../../core/std/utf8_search.vive).
  A family or fragment can also take a list after a space, as in
  `expand CopyFields dst src [x y]`. Attach a subscript directly
  to its operand. In a static loop, use `w{(i + 9) % 16}` to name
  a neighboring word, as in [SHA-2](../../core/std/sha2_rounds.vive)
  (VC-015).
- A nested loop can draw from a code family or table in the same scope
  as its outer loop. The [B-tree iterators](../../core/std/borrowed-iteration.md)
  use one [table](../../core/std/iter_steps.vive) to generate forward and
  backward operations on keys and values (VC-015).
- Indent the members under `codes Status =` or
  `codes Status columns label:bytes`. They keep their native
  values, spellings and lookup order (VC-012, VC-013, VC-015).

### Work directly on views and records

- Pass, return or traverse `src[start,n].words[i,m]`. The first
  window counts bytes and the second counts words. Use
  `src[first..stop]` for a half-open range or `src[first..]` for
  a suffix. Bounds are evaluated once. A reversed range refuses.
  [Named layouts](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place)
  survive a window or a call with one concrete result. Positional
  and logical calls share the same loan proof (VC-005, VC-014).
- Pass `rows[i][..cut]` and `edit rows[i][cut..]` to read one
  part of an indexed element and edit the other. The first
  selection captures the index. Both windows refer to the same
  element even if a later call edits the index (VC-003, VC-005).
- Access a [readable field](../../surface/SYNTAX.md#declare-a-record-layout)
  through an array or buffer of private records. The other fields
  and the constructor stay private (VC-004, VC-012).
- Use `..0` for nested products containing empty buffers or slot
  stores. If a later initializer refuses, previously created owners
  are released in reverse order (VC-001, VC-004).
- A C++ caller that requests a fresh tuple constructs it after the
  call succeeds (VC-005, VC-016).

### Compile shared code

- A [package worker](../../core/design/packages.md) has one entry.
  A unit can specialize its copy for individual inputs shared by
  all local calls. If those inputs save too little work, it can
  group calls by their known arguments. Every site must be covered,
  and the groups together must cost no more than one general body.
  For a single body that still makes calls, the estimated
  saving must cover the remaining work. An exported entry keeps
  its full input domain (VC-003, VC-016, VC-019).
- The [loop optimizer](../../core/design/loop-optimizer.md) can
  group complete fields, use a successful last-element check to
  bound a traversal and combine bitwise AND or OR at the input
  width. A proven bound on a loop input can narrow a comparison
  and the value it selects. Other operations keep their usual
  width. An empty fold retains the entire seed. Strict floating-point
  operations recheck the controls after a host accessor
  (VC-001, VC-003, VC-014).
- Bounds analysis shares unchanged slot ranges across branches.
  It keeps the strongest evidence common to the incoming edges.
  The verifier checks each proposed removal (VC-019).

### Compare and convert numbers

- [Integer comparisons](../../surface/SYNTAX.md) accept signed
  `min` and `max`. Write `min(max(n, -16), 15)` for a signed
  input. Both literals inherit its type (VC-001).
- The [row proof](../../proofs/lean/ViveProofs/Exports/Axis.lean)
  checks both exports of `byte_rows_envelope`, including the two
  results and refusal on overflow (VC-001, VC-005).
- [Integer and binary32 conversions](../../core/std/primitives.md#convert-integer-and-binary32-rows)
  use one signed stride per dimension. Use the checked module to
  choose the rounding direction. The native module can use the
  current thread’s controls when given permission (VC-001, VC-019).
- A packed floating-point loop can replace a pure word operation
  with zero when it proves the bound for every lane. The original
  scalar expression handles nonfinite operands in this case
  (VC-001, VC-014).

### Use optional packages

A package can select a bundled library with `cpython = { sdk = true }`.
See [CPython object ownership](../../core/packages/cpython/README.md)
for reference transfer, callback cleanup, and private tuple and list
builders. The host supplies the Python headers, holds the interpreter
lock and grants the foreign operations. Other packages need no Python
headers. A [package lock](../../core/design/packages.md) identifies
bundled libraries by SDK revision so it can move with the wheel
(VC-004, VC-012, VC-016).

## Draft 458 / contract 471 — Grouped calls, byte layouts and numeric operations

Existing callers need no changes. On a program with several errors,
the first reported location can change.

### Express a whole operation

- Write `return 1 first last`, `fail first last` or `x y = y x`.
  Reads see the original values. Keep a comma between a group and an
  expression. Named signatures and typed roles also work in braced modules.
  See the [map API](../../core/std/map.vive) (VC-002–005).
- Use `for i, set row in rows` to update a named place on each iteration.
  Mark a [fragment input](../../surface/SYNTAX.md#capture-a-value-in-a-fragment)
  `x:expr` to evaluate it once.
  [EachBit](../../core/std/bit_indices.vive) visits a snapshot of a mask.
  `ReserveTo`, `ReserveSlots` and `UpdateSlot` capture the count or index
  once, including when it comes from a call (VC-014–015).
- [Name a byte layout](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place)
  with `packed Packet words:u32le marker:u16be[3]`. Read or edit
  `packet.words[i]` or `packet.marker`. Pass or return
  `packet[start,count].words` to interpret a byte window as words.
  A compound update evaluates the range and index once. The
  [editor](../../editors/vive/README.md) shows field widths and offsets.
  Compare an unsigned octet sequence directly with a byte view or literal
  (VC-001, VC-005, VC-014).

### Compute with typed values

The following operations use the existing typed arithmetic and call
rules (VC-001, VC-005, VC-014).

- When one integer operand's range contains the other's, the expression
  can use the wider type. Each inner operation retains its own range.
  `T.msb_mask` and `T.bit_mask` describe the encoding. `T.min.bits` and
  `T.max.bits` sign-extend negative endpoints to word width.
- `f32(count)` rounds directly from the integer, including its sign.
  Ambient `min(x y)` and `max(x y)` evaluate both operands and keep the
  first on ties and unordered comparisons. [Rules and examples](../../surface/SYNTAX.md)
- [Encoding keys](../../core/std/primitives.md#compare-floating-point-encodings)
  distinguish signed zeros and NaN payloads. The
  [proofs](../../proofs/lean/ViveProofs/Arithmetic/Order/Result.lean)
  cover the keys and their inverses for binary32 and binary64.
- [Convert numeric encodings](../../core/std/primitives.md#convert-numeric-encodings)
  with configurable FP8 layouts, BF16 and binary16. For strided rows,
  reversed axes or broadcasts, `float16_rows` and `binary16_rows` share
  the same API. The latter requires an assembly grant.
- [Unsigned limb remainders](../../core/std/primitives.md#unsigned-limb-remainders)
  reuse the result span. A short span or zero divisor leaves it untouched.
  Lean proves the digit estimate and correction under the long division invariant.

### What the compiler checks

The [frame checker](../../core/design/explicit-typing.md#starting-without-admission-masks)
collects local return obligations once and visits joins in reverse postorder.
The source checker tracks nested edits, typed ranges, returned loans and
output places on both exits. A call in a loop condition starts with a vacant
result each time. A call can initialize a fresh record or array at its final
location (VC-015–016). A [private callback](../../core/tests/integration/foreign_callback/README.md)
can receive different values from C and from Vive. The optimizer treats
its inputs and results as externally visible.

[Word analysis](../../core/bench/optimizer/word-narrow/README.md) keeps
width bounds across calls and conditional branches. Selection, bitwise
reductions and masked arithmetic can use 32-bit intermediates.
[Byte predicates](../../core/bench/byte-ranges/README.md) recognize uniform
and repeated data, including partial copies. The
[loop optimizer](../../core/design/loop-optimizer.md) can prove that a
store fits and still return the last full-width result. A fitted read
also proves an optional input is present. A stable condition can choose
the input view once for all iterations. A refusal exposes
the same completed prefix (VC-019).

## Draft 457 / contract 470 — compose calls, fields and checked loops

### Give values a name only where it helps

- In a [call or constructor](../../surface/SYNTAX.md#pass-positional-values),
  `f(a b)` supplies two inputs, even if a place named `ab` exists.
  The same rule applies to `if try`. Use commas around expressions.
  `cells[Status::Open]` is a single positional input.
- [Select a call result](../../surface/SYNTAX.md#read-part-of-a-call-result)
  with `fetch(key)?.value` or `load(..)?[i]`. The call runs once,
  in operand order. Refusal skips the read. A borrowed result retains
  its original storage and element type
  ([VC-003](../../surface/spec/SPEC.md#vc-003)).
- [`using on fail name := acquire()?`](../../surface/spec/SPEC.md#scoped-disposal) installs
  cleanup only after acquisition succeeds. A successful scope may
  move the owner to its caller. Use `using` for cleanup on both exits.
- Write [`place rows[i](low high)`](../../surface/SYNTAX.md#name-a-place-and-choose-its-lifetime)
  to capture the index once. Each read and edit uses the current
  contents of that record. Tested calls retain edits on either exit.
- Use [`..row` or `row(..)`](../../surface/SYNTAX.md#share-a-signature-across-procedures)
  to open the fields of a typed input role. A declared input signature
  takes priority for `..row`. Use `codes: * Event Outcome` to open
  the members of both code families.
- [`.msb`, `.high` and `.low`](../../surface/SYNTAX.md#compute-with-a-types-bit-layout)
  read the highest bit and the two halves of a numeric encoding.
  The operand's type supplies the width. [Wide division](../../core/std/word_product.vive)
  binds both halves with `high low := ..d`. Fields of a record with
  these names retain their meanings.

### Choose arithmetic where the formula is defined

Add `ambient` to an [arithmetic declaration](../../core/design/packages.md#use-the-callers-floating-point-rounding-mode)
to use the caller's floating-point environment. A procedure can override
the declaration with `[checked]`, `[wrapping]` or either followed by
`ambient`. A package still needs permission to use ambient operators.

### Reuse facts and work

- [Checked arithmetic](../../core/design/loop-optimizer.md#search-for-the-first-field-satisfying-a-masked-comparison)
  can use a comparison on the incoming edge to prove a product's
  upper word. Search loops can scan 16-, 32- and 64-bit fields
  in either byte order and recover the first match.
- [A length comparison](../../core/tools/optimizer.md) can prove that
  a dense element exists. Sparse storage still requires evidence of occupancy.
- [A loop](../../core/design/loop-optimizer.md) can pick its input streams
  once when the same condition holds on every iteration. Only the chosen
  path must fit. Direct maps write full-width results in address order.
- An [integer map](../../core/design/loop-optimizer.md) can replace
  a tested value with a literal independently in each lane. Both
  kinds of lane map respect the worker’s saved banks.
- [Packed transposes](../../core/std/README.md#transpose-strided-matrices-and-packed-panels)
  have x86-64 and Arm implementations for three, six and twelve
  output columns. The API and checked fallback are unchanged.
- [Philox](../../core/std/README.md#generate-a-philox4x32-10-block)
  can fill a whole sequence of blocks or a window starting at any
  lane. Both share the single-block permutation and counter order.
- [Package builds](../../core/design/packages.md) can render changed
  workers from the preceding plan without decoding it again.
  A unit with shared state includes the provider headers required
  by its imported calls as well as by its stored types.

For a [map that returns a wider value than it stores](../../core/design/loop-optimizer.md),
the last iteration that fits can compute the full result in the original
loop. Earlier lanes need only the stored bits.

The [source reader](../../surface/SYNTAX.md#read-part-of-a-call-result)
can follow a single returned or assigned projection. For more complex
operands, check `sourceFramed` and name intermediate results if needed.
The [map](../../core/std/owned_hash_map.vive) and
[view](../../core/std/byte_views.vive) libraries use the scoped
failure handler to return or transfer a value on success.

Existing callers need no changes. If a call relied on two separated
names being read as a single name, write that name without a space.

## Draft 456 / contract 469 — share layouts and shorten calls

### Write and edit calls

- [Return one value](../../surface/SYNTAX.md#return-one-value) with
  `fn half x => x >> 1` under `places: word`, or specify the type with
  `-> :u32`. A framed caller binds an unnamed output by position.
  Use an explicit type in a reusable signature or interface. The
  signature tool suggests a fresh destination
  ([VC-003](../../surface/spec/SPEC.md#vc-003)).
- [Open a record](../../surface/SYNTAX.md#borrow-or-copy-record-fields)
  with `s(low) := next()?` or `for i, job(start limit) in &jobs`.
  Each short name follows the field's lifetime and permissions
  ([VC-005](../../surface/spec/SPEC.md#vc-005), [VC-014](../../surface/spec/SPEC.md#vc-014)).
  To keep a copy, use `count := ..row` for the field's type or
  `count = ..row` for the destination's type.
- Group success outputs as `-> first last:u8 count:word`. On refusal,
  write each type separately, as in `! code:u8 limit:word`
  ([VC-003](../../surface/spec/SPEC.md#vc-003)).
- Write `if try advance value step` to test a framed call.
  Use [`if try invoke advance(.., step: 1)`](../../surface/SYNTAX.md#forward-arguments-by-name)
  to forward the other inputs and outputs. Use `if !try` to handle refusal first.
- [Inspect an assignment or call](../../core/design/checked-declarations.md#inspect-a-call)
  with `vive inspect FILE PROCEDURE line:N --shorten`. The
  [editor](../../surface/EDITING.md) also checks edits that open a
  record at a shared header and shorten its uses. It compares instructions,
  names and permissions in each affected procedure.

### Share declarations

- [`static codes`](../../core/design/packages.md#derive-a-lookup-from-several-code-families)
  copies names and integer assignments, including gaps. In
  `static for i, member in Color`, `i` counts from zero even when
  `member` has a different assigned code.
- With `types Lane: Phase`, `Phase::Busy` resolves to `LanePhase::Busy`.
  With `codes: Phase::*`, a match arm can use `Busy | Waiting`.
  An import that adds a competing declaration rechecks affected callers.
- In `static for field in [left right]`, each name is a row. Separate
  multi-column rows with a comma, as in `[left 2, right 4]`.
  A family or fragment accepts the same rows as a static loop.
  A condition such as `static if width > 1`
  [selects rows](../../core/std/primitives.md#generate-operations-on-little-endian-integers)
  after substitution and before checking the body.
- An [assembly leaf](../../core/tools/native.md#native-instructions-and-module-selection)
  can use a shared signature or write `private asm fn swap x:word -> y:word`.
  Refusal preserves the inputs and produces no result
  ([VC-013](../../core/spec/SPEC.md#vc-013)).

### Work with packed data

- [`samples:bytes<u24be>`](../../surface/spec/SPEC.md#read-and-write-packed-fields)
  indexes complete 24-bit values. `samples.bytes` includes the trailing
  bytes. [`samples.stride`](../../surface/SYNTAX.md#find-the-size-of-a-native-row)
  gives the field width in bytes, even before a view is open.
- [Looping over complete fields](../../core/design/loop-optimizer.md#search-for-the-first-field-satisfying-a-masked-comparison)
  bounds the index so its byte offset cannot overflow. If the caller
  supplies an independent range with `over`, each offset is checked.
- Packed views and plain bytes follow the same
  [rules for borrowing a position](../../core/spec/SPEC.md#positions-in-mutable-bytes).
  Two endpoints evaluated before an edit keep their shared boundary.
  When several shared results use one destination, the last result in
  the signature determines its final value.
- In `data[start()?,count][i] += delta`, both accesses use the
  same window. The checker rejects overlapping loans through the
  parent. [`ByteWindows`](../../surface/SYNTAX.md#visit-a-collection)
  opens corresponding rows of several views, each with its own pitch.
- The [native transpose](../../core/std/README.md#transpose-strided-matrices-and-packed-panels)
  can split packed records into three, six or twelve columns on
  little-endian AArch64. The last vector stays within the given extent.
- [BF16 conversions](../../core/std/primitives.md#pack-two-planes-of-bf16-values)
  pack pairs, select one half of a word or fill the other half. Portable
  and native providers agree on subnormals, signed zero, NaNs and
  short inputs. The [Reference conversion laws](../../proofs/lean/ViveProofs/Arithmetic/BFloat16/Result.lean)
  include widening with subnormal flush. The [floating-point library](../../core/std/README.md)
  shares operation names between its assembly leaves and wrappers.
- The [portable table lookup](../../core/std/README.md#translate-bytes-with-a-lookup-table)
  selects the cell width once for a complete grid. Both implementations
  preserve the written prefix when a later row is short.

### Compile and inspect a procedure

- The [package planner](../../core/design/packages.md#compile-a-host-export-with-its-callees)
  counts work left after substituting known arguments and how many callers
  might duplicate it. Repeated calls can reuse retained inputs and slot
  addresses in a frame private to each activation.
- When dense cases forward the same values to different linked
  workers, the [C emitter](../../core/design/packages.md#compile-a-host-export-with-its-callees)
  can prepare one argument list. Entries sharing a state disposer
  also share the frame declarations and integer helpers in their C unit.
- [Bounds analysis](../../core/design/loop-optimizer.md#when-a-check-can-disappear)
  checks final addresses in each worker. Bounds on both operands can
  prove that a sum cannot wrap. An address proves that a checked product fits only
  within a nonwrapping prefix, even for
  [reverse strides](../../core/tests/integration/typed_lanes/words.vive).
  [Inspect an access](../../core/tools/optimizer.md#explain-a-missing-bounds-check)
  to find the instructions that established the bound.
- To avoid long searches, the solver tries independent inputs and
  propagates their values through word expressions. A trial can only
  keep an access check. Omission still requires a certificate.
- A loop group checks each unresolved predicate separately. It can
  call a helper with the same read-only scalar in several positions.
  The [source reader](../../core/tests/integration/object_views/README.md)
  follows declared field indices, projections and traversals.
- A narrower load stays inside the original field. Its access check
  covers the entire field. In a map, a mask or shift can use the width
  of the operation consuming it. A single-candidate name lookup checks
  the complete spelling.
- If removing a check leaves its failure block without a C label, the
  [host reader](../../core/design/checked-declarations.md#check-proof-coverage)
  parses the unreachable block and checks the live access.
- [Host bindings](../../core/design/packages.md) apply the same address
  limit to byte and typed views. The [C reader](../../core/Vive/C/Views/Runtime/Elements.lean)
  checks the active helper before using its flat-address proof. A
  resident edit checks the index even when its callback never refuses.

Existing callers need no changes.

## Draft 455 / contract 468 — share row algorithms and call signatures

### Write and inspect shorter calls

- Use [`..shape ..`](../../core/std/README.md#translate-bytes-with-a-lookup-table)
  to fill inputs from a visible record, then from local names. An explicit
  argument such as `count: limit` wins. Transfers still require `move`.
  Editing the record can change which names bind, so a warm build looks
  them up again.
- Write [`pair.score(..3, 5)?`](../../surface/SYNTAX.md#forward-arguments-by-name)
  to repeat a literal across inputs. Vive checks the literal separately
  at each position. Explicit named inputs take precedence.
- Extend a named group with [`signature Work ..Queues edit completed:word`](../../surface/SYNTAX.md#share-a-signature-across-procedures).
  `fn visit ..Work limit:word` inherits the group’s names, types and loans.
  Adjacent typed groups work in both `signature:` and `places`.
- Under [VC-012](../../surface/spec/SPEC.md#vc-012),
  `pairs[i].advance(n)?` applies the usual method lookup to the indexed
  place. Vive evaluates `i` once before the other inputs.
- A signed integer condition succeeds for a positive or negative value.
  `!n` tests for zero.
- `codes: Color::* State::* Result` opens bare names from the first two
  families. In a long [`static codes` declaration](../../core/design/packages.md),
  group names on indented lines under `columns`.
- With the [installed compiler](../../python/README.md#look-up-a-call),
  run `vive signature FILE --entry NAME` on an unfinished file.
  On a checked file, `vive inspect FILE PROCEDURE line:N --shorten`
  can suggest a shorter call with the same checked frame and instructions.

### Choose a library operation

A standalone [`import std/byte_translate.vive`](../../core/std/README.md#add-a-module-to-a-program)
uses the bundled library when no local file or editor replacement exists.
Write `./std/` for a local path only. Package dependencies and native
grants remain explicit.

- [Byte comparisons](../../core/std/primitives.md) can test two windows
  for equality, or test all rows against the first with
  `byte_rows_equal(data, origin, width, rows, pitch)?`. Rows may touch,
  overlap, have gaps or run in reverse.
- [Table lookups](../../core/std/README.md#translate-bytes-with-a-lookup-table)
  map byte indices to 1-, 2-, 4- or 8-byte cells. `byte_lookup_rows`
  handles strided inputs and combines complete, contiguous rows.
- [Transpose](../../core/std/README.md#transpose-strided-matrices-and-packed-panels)
  can copy a matrix in column order or load a panel from groups of packed
  rows. The optional native provider can also publish by strip. The
  operation determines which writes survive a short input.
- [BF16 conversion](../../core/std/primitives.md) can round a subnormal
  binary32 input to a signed zero **before** narrowing. Select
  `bf.narrow_flush_row` for this rule. `bf.narrow_row` preserves
  gradual underflow.
- [Packing](../../core/std/packed-words.md) gathers or spreads low bits
  in four byte lanes. [Integer NaN tests](../../core/std/ieee_bits.vive)
  classify or canonicalize binary32 and binary64 encodings.

### Work across a native boundary

- [Python callers](../../python/README.md#keep-a-vive-value-between-calls)
  can keep an opaque Vive record across calls and dispose of it at the
  end of the scope. The native compiler supplies its layout.
- [Instruction blocks](../../core/tools/native.md) can name physical
  register operands. Only marked operands such as `@mask` are replaced.
- An [entry-specific inline request](../../core/design/packages.md)
  can name an imported helper in that entry’s local closure.

### Reuse facts during compilation

- Under [VC-005](../../surface/spec/SPEC.md#vc-005), the
  [loop planner](../../core/design/loop-optimizer.md) traces byte
  windows to their allocation. It can check the bounds of a rectangle
  of updates in one view while preserving row order.
- The [package planner](../../core/design/packages.md#compile-a-host-export-with-its-callees)
  prices a scalar helper by its most expensive reachable path. Small
  total expressions that feed comparisons or narrowing stores can join
  the caller’s checked body. Ordinary range analysis must still prove
  the value fits. Word operations on literals supply known call inputs.
  When every context produces just one constant, each costs one word.
- [Worker planning](../../core/design/packages.md#what-the-compiler-reuses)
  shares packed definitions with matching import permissions. Instruction
  equality is derived at build time. The installed compiler no longer
  needs the Lean elaborator.
- The frame checker [builds occupancy](../../core/Vive/Core/Check/Flow/Presence.lean)
  a word at a time and [skips settled states at joins](../../core/Vive/Core/Check/JoinProof.lean).
  Its proofs preserve each slot’s state and the first error.
- The [C readers](../../core/tests/integration/object_views/README.md)
  check literal contents in a worker separately from the public entry.
  They share a model of byte comparison. A borrowed byte subrange is
  checked against its parent in bytes.
- Looking up a [nominal type](../../core/design/packages.md#what-the-compiler-reuses)
  once can serve several ownership or native planning queries in the same
  declaration scope. A [pure integer conversion](../../surface/SYNTAX.md#widen-a-value-and-keep-the-original-arithmetic)
  leaves earlier inputs in place. If the name resolves to a procedure
  that can edit them, the compiler still saves their earlier values.

Existing callers need no changes.

## Draft 454 / contract 467 — reuse types, fields and borrowed inputs

### Write a shorter procedure

- Under [VC-001](../../surface/spec/SPEC.md#vc-001), a read, argument or
  fresh integer reply can widen when its whole range fits the full
  destination type. Arithmetic keeps its original width. A failed
  call leaves a live destination alone. Equal ranges copy directly.
  Conversions to a different restricted range still check the value.
  A literal in a nonnegative range can test an integer place directly.
  [Worked example](../../surface/SYNTAX.md#widen-a-value-and-keep-the-original-arithmetic)
- In an integer set, names opened by `codes:` can appear alongside
  literals. Write `tag in [Read Write 7]` for simple members on one line.
  A family prefix restricts the names to that family.
- Open a [type prefix](../../surface/SYNTAX.md#use-local-names-for-related-types)
  with `types Pixel: *` or a [procedure prefix](../../surface/SYNTAX.md#select-calls-from-a-procedure-family)
  with `calls color: *`. Existing names and explicit selections take
  precedence. A cached build rechecks collisions and missing selections,
  even when an explicit name is unused.
- Under [VC-012](../../surface/spec/SPEC.md#vc-012), when a receiver
  has no method `advance`, `row.advance(n)?` can call a visible
  function such as `advance(edit row, n)?`. Transfers still require
  an explicit `move`.
- Group [simple result names](../../surface/SYNTAX.md#bind-and-return-several-results)
  as in `width height := dimensions(frame)?`. The usual order of
  evaluation also makes `first second = second, first` a swap.
- In [templates](../../surface/SYNTAX.md#visit-and-copy-record-fields)
  write `expand CopyFields dst src Row` for simple operands. Keep
  parentheses around calls with a row list.

Try `--shorten` on a cast. For a batch, use
[`vive package inspect ROOT --edits changes.json`](../../surface/EDITING.md#try-shorter-spellings-in-a-package)
and check `joint` before applying the selected edits.

### Share data without changing its layout

- For [VC-001](../../surface/spec/SPEC.md#vc-001), a `struct` can
  use the file's `places:` default for trailing untyped fields.
  In `struct Page bounds(start limit):Span tag:u8`, `page.limit`
  names `page.bounds.limit`. Construction, reflection and native
  layout still see the stored fields `bounds` and `tag`. The selection
  is visible to an importing package, even when the layout stays the same.
- An [expression call](../../core/tests/integration/object_views/README.md)
  can lend one typed view to several readers. Each extra reader gets
  a shared window after operand evaluation and can return a loan on
  the same parent.
- Under [VC-012](../../core/design/packages.md#borrow-a-mobile-record-from-a-host-method),
  a host method can borrow a mobile record by reference. The reader
  can pass to nested calls in the same domain and must stay inside
  the callback.
- Under [VC-005](../../surface/spec/SPEC.md#vc-005), compare two
  byte ranges or two typed integer windows with `==` and `!=`,
  even when they overlap. A byte operand can be a quoted literal.
  For a parameter `T`, the [Core projection](../../core/spec/SPEC.md#vc-007)
  infers `integer(T)` and `bytePlain(T)`.
  [Generic comparison](../../core/tests/integration/object_views/README.md)

### Library and optimizer

The library provides `i64_magnitude`,
[bit packing across eight bytes](../../core/std/packed-words.md#pack-the-same-field-from-eight-bytes),
[SplitMix64](../../core/std/README.md#mix-a-splitmix64-state-word)
and [Philox4x32-10](../../core/std/README.md#generate-a-philox4x32-10-block).
The counter, key and four result words let callers manage their own
stream positions.

An optimized build can import an integer expression that costs no more
than a call, fold a fixed table read and construct a fresh aggregate
in place. Code-name lookup compares literal words or probes an index.
Both match complete byte strings. Repeated element lookups can reuse
an earlier check if the same element survives every incoming path.

A [counted scan](../../core/design/loop-optimizer.md) of encoded
integers can test several adjacent fields at once. If a group could
contain the stopping value, the original loop examines it in order.
Short inputs keep their original refusal behavior.

After an unsigned value is widened to a word, the optimizer
retains its upper bound. Native entries and foreign grants check
typed element counts against the remaining addressable space
before scaling to bytes. Empty and invalid ranges behave as before.

[Package imports](../../core/design/packages.md) share the index of type
providers across files. The cache remembers the names that could change an
alias, a constructor or a call. A wrapper imported into a loop can expose
a constant argument to the same worker specialization as a direct caller.

The [reader for emitted C](../../core/design/packages.md) checks the count,
width, alignment and address of each typed host range. It can certify
byte equality under the standard C `memcmp` contract.

For a receiver call, an incremental build observes the interface
implementations for that [value type](../../core/Vive/Core/IR/ValueType.lean)
and method. It rechecks the caller if adding a binding changes the target
or makes the call ambiguous.

Existing callers need no changes.

## Draft 453 / contract 466 — reuse named operands and specialize shared workers

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001),
`low, high := ..sample` reads fields in destination order. Each
destination in the range needs a name. The projection preserves
the tuple’s simultaneous update and refusal rules.

For a single flag, `Event::Stop.mask` yields the bit at the assigned
code. Use `maskof` for several flags or a condition. A code outside
0 to 63 has no word mask.

The package planner can import a shared worker when known call
arguments leave smaller, call-free bodies within the remaining
instruction budget. The worker keeps its external calling
convention. Editing its branches can change which callers import it.

[VC-001](../../surface/spec/SPEC.md#vc-001) defines
`x.bits[start,width]` for scalars. A checked shift keeps its refusal
edge, even with a zero-width mask. Numeric types expose their bit
width and floating types also expose the exponent and fraction
widths and the exponent bias.

Use `set row(low, high)?` to check conversions while updating
selected fields. On refusal, earlier writes remain visible. A
static loop can take grouped names and cells, as in
`static for name mode in [first 0, last 1]`.

An optional `vive inspect --shorten` trial offers a shorter argument
list when it leaves the checked caller unchanged. Existing library
interfaces for checksums, floating encodings and common byte
prefixes retain their contracts.

[Named inputs](../../surface/SYNTAX.md) can open a whole record or
chosen fields using the declared type and access mode. A static
range binds one name to each ordinal below its literal bound.
The independent header and family readers cover both forms.

A separately compiled [table reader](../../core/design/packages.md)
can share the defining worker’s immutable storage. The hidden symbol
includes the element width and count. The callable ABI is unchanged.
The [integer conversion families](../../core/std/primitives.md) round
and saturate IEEE values using integer arithmetic.

[Record construction](../../surface/SYNTAX.md#construct-records-from-named-inputs)
can take its nominal type from a declared destination. Integer types
expose their representation’s signedness, and `word.from_bits`
keeps the original 64-bit word. `SaturatingCast` uses these properties
to specialize one rounding algorithm for a pair of scalar types.

Packed readers use the callable table interface so they can link to a
replacement of a different shape. The optimized unit replay accounts
for the sharing mode and each table shape on a recorded boundary.

A file or procedure can use `codes: Color::*, Status` to read members of
`Color` as bare values. Places keep their existing meaning. Qualify an
ambiguous name or a read that could instead refer to later storage.

`RoundedInteger` specializes a scalar conversion using a named rounding
operation and clamps the rounded result to the destination range. The
optimizer can lend an immutable field to a read-only worker when the
call cannot observe the address of the original copy. A loop can also
transfer fields backwards and copy complete pairs while keeping the
neighbouring field intact. Short or failing transfers resume in order.

A procedure’s static loop can pass a generated worker name or a
qualified member to a fragment. For example, `expand Read(read_{F})`
selects a worker at specialization time. Both field transfers with
matching directions and calls with fewer source operands preserve
their ordered results.

Existing code needs no migration for these forms.

## Draft 452 / contract 465 — share declarations and borrow selected fields

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001),
`row(width pitch):&Shape` brings just those fields into scope. A
forwarded place supplies a shared reference when the callee requires
one. The loan starts at that argument. A later operand can no longer
edit the same place. To keep the earlier value, make a copy before
the call and pass it explicitly.

Write `T[n]` or `T[]` in a Surface type annotation for a fixed array
or a borrowed slice. An explicit type argument in a call still uses
a named type. Under [VC-001](../../surface/spec/SPEC.md#vc-001),
`Sample(..)?` checks integer fields in order. A value that does
not fit refuses before the next field is evaluated. Arithmetic keeps
its input domain. A numeric table can declare several typed columns
or a flat stream of floating values. It indexes them by row number.
Existing calls and ordinary constructors retain their selection rules.

Under [VC-005](../../surface/spec/SPEC.md#vc-005), `data[..count]`
borrows the first `count` elements. The count is evaluated once.
Under [VC-004](../../core/spec/SPEC.md#vc-004), the
[standard acquisition fragment](../../core/std/README.md) can create
an empty store for each field of a record. If a later acquisition
refuses, cleanup proceeds in reverse order. A checked take and
restore can skip writes to fields still present in the cell.
[Compare the generated code](../../core/tools/optimizer.md)
with `--without slot-restore`.

[Named codes](../../core/design/packages.md#attach-attributes-to-named-codes)
can fit on one line. An explicitly named `static codes` provider
can supply rows for declarations across acyclic imports. The C
header can use the same rows for enumerators, names and values.
Under [VC-001](../../surface/spec/SPEC.md#vc-001), floating types
now name infinity and a quiet NaN. Use `T.from_bits` to request
a specific payload.

[Native instructions](../../core/tools/native.md) preserve literal
braces in AArch64 vector register lists. Other targets keep their
existing assembly dialect.

Use [byte translation](../../core/std/README.md#translate-bytes-with-a-lookup-table)
to apply a lookup table to an immutable byte sequence. The portable and
native providers retain the prefix written before refusal.
On little-endian AArch64, the native CRC provider can combine CRC
and polynomial multiplication for complete 512-byte groups. Both
native providers require an assembly grant.

## Draft 451 / contract 464 — write through typed receivers and share table rows

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001),
`calls lane: next` makes `lane_next` available as `next` in the
current file. A method can use a record field as its receiver.
The first live parameter determines whether the call edits or
borrows the receiver. A shared loan starts before later arguments,
so an argument that edits the same storage is rejected. Evaluate that
edit before the call if the receiver should observe the new value.
Transfers still require an explicit `move`.

Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003),
`if test then statement` runs one ordinary statement when the
test succeeds. `set rows[i](left, right: x)` selects the row
once and writes each field in order. A later refusal preserves
earlier writes.

[Code tables](../../core/design/packages.md#attach-attributes-to-named-codes)
can group distinct names that share attributes. A labeled cell
overrides one default. Each name keeps its own C entry.

[Packed floating fields](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place)
such as `src.f32le[at]` preserve every bit. Use `T.from_bits` and
`.bits` to work with a scalar's encoding. For narrow integers,
`T.from_bits` keeps the low bits and `T(x)` checks the value's range.

[Numeric formatting](../../core/std/serialization.md#formatting-words)
can write decimal and hex digits into the end of a supplied buffer.
`ReserveSlots` grows sparse storage while preserving item positions.
The [package builder](../../python/README.md) shares declarations across
C exports and can reuse a named cache across checkouts. It rechecks
source permissions when a symlink changes the source location.

## Draft 450 / contract 463 — name a borrowed input once and reuse its fields

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001),
`..span:&Span` takes one shared reference and makes its fields
available by name. `&Span` has the same backing and permissions
as `ref<Span>`. `types Lane: Packet Header` supplies file-local
names for two declared types. After ordinary lookup, a transparent
receiver alias can use the methods of its underlying type.
Published signatures still use the full type names.

A fragment may declare `local {name}` for scratch storage in a
logical procedure or an embedded frame. Each expansion has its own
binding. **Remove the fourth argument of `UpdateSlot`** when moving
from draft 448 or 449. It now saves the index privately. Capture a
separate value in the caller if its body uses the original index.

Integer types expose their inclusive bounds as `T.min` and
`T.max`. Whole decimal literals round directly to a known floating
precision. Both rules keep existing arithmetic and refusal behavior.

An [assembly block](../../core/tools/native.md) can contain native
instruction lines and register ranges. The native compiler still
interprets those instructions for its target. A
[package build](../../python/README.md) can reuse another build’s
cache without modifying it.

## Draft 449 / contract 462 — reuse fields and names across calls

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001),
`draw(..point, color: blue)?` reads matching fields from `point` and
supplies `blue` for `color`. Arguments still run in parameter order.
Forwarding can use a visible place, including a whole-place alias.
An initializer can refer to an outer binding of the same name.
A tuple can fill consecutive results with one scalar literal.

`for i in ..n` starts at zero under
[S-ITER-001](../../surface/spec/SPEC.md#s-iter-001).
A comparison can use the wider operand’s integer type when every
value of the other type fits. Arithmetic retains its declared domain.
Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003),
`maskof(Access, Write: enabled)` sets the bit when `enabled` is true.

Use `imports rows bounds` for sibling source files. Individual imports
and explicit arguments remain valid. If a call formerly picked up a
compiler temporary, supply the intended argument explicitly.

## Draft 448 / contract 461 — reuse declarations, whole views and statement blocks

[S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001) and
[S-FRAME-002](../../surface/spec/SPEC.md#s-frame-002) add `struct` for
a C-layout record with checked copy and forget permissions. A
`signature:` line supplies parameter and result types by name in
subsequent headers. It leaves local variables alone. If a grouped
field named `struct` begins a line, write its type explicitly.

Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003), a
`columns:` line supplies common types for later code tables. A
multiline static list can also supply table rows. A bare `c` requests
the conventional C macro name. Explicit names remain valid.

A whole view `xs[..]` evaluates the place once and borrows its
initialized elements under [VC-005](../../surface/spec/SPEC.md#vc-005).
A statement fragment can place an indented caller block once with
`..body`. The library uses this in
[`UpdateSlot`](../../core/std/acquire.vive). Existing calls, published
layouts and handwritten cleanup keep their meaning.

## Draft 447 / contract 460 — choose code names once per file

Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003), a
`codes:` line at the left margin selects the families for later
procedures in that file. A body can replace that selection. With
several families, qualify sets and shared names. The compiler checks
that each relative member is unique after static row substitution.
Existing qualified names and single-family procedures need no edits.

The Python SDK includes compiler diagnostics when printing a
`CalledProcessError` traceback. The exception and its captured
streams remain available to callers.

## Draft 446 / contract 459 — infer and transfer nested inputs

Under [S-FRAME-002](../../surface/spec/SPEC.md#s-frame-002), a generic
call can use the types of its other arguments and results to infer
the type of a nested expression. A consuming parameter can take a
computed value, and `using name:Type = expression` can set its type.
Existing local owners still require `move`. Evaluation order and
the checked states on each exit are unchanged.

Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003), a bare
`_` in a static loop skips a column. Rename any such column whose
value you intended to substitute. Each nested loop may skip its
own columns. Named template parameters keep their meaning.

See the [hash map](../../core/std/owned-collections.md#use-a-hash-map)
and [partition search](../../core/std/README.md#find-the-first-index-that-fails-a-test)
for examples. Both additions use the existing Core calling convention.

## Draft 445 / contract 458 — publish C function signatures

Under [VC-013](../../core/spec/SPEC.md#vc-013), a library can export
a [signature table](../../core/design/packages.md#read-function-signatures-from-a-library)
with the same C types as its header. Dynamic clients can bind exports
directly from the loaded library. Existing packages and calling conventions
are unchanged. To opt in, set `signatures` under `[native]` to a new
public data symbol.

## Draft 444 / contract 457 — scope field and code names

Under [S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003), a braced
template parameter replaces only explicit occurrences of that name in
braces. This lets a caller use a variable named `field` while a library
iterates over `{field}`. The [record operations](../../surface/SYNTAX.md#visit-and-copy-record-fields)
and grouped acquisitions now preserve caller names. Use `FillFields`
to assign the same value to selected fields in order.

An indented procedure can select [one code family](../../surface/SYNTAX.md#choose-a-code-family-for-one-procedure)
with `codes: State`. A following `::Ready` then means `State::Ready`.
These rules leave the Core ABI and arithmetic modes unchanged.
Use this edition to compile source or import templates with braced parameters.

## Draft 443 / contract 456 — forward inputs and collect results

Under [S-FRAME-001](../../surface/spec/SPEC.md#forward-named-places-and-select-continuations),
`f(..)?` on an input-only logical function applies the same conversions
and reads as an explicit logical call. The forwarded range supplies the
required edit and move markers. Use `invoke` for a physical frame.

Under [VC-013](../../core/spec/SPEC.md#vc-013), the C++20
[status reader](../../core/design/packages.md#read-a-field-without-creating-another-owner)
can collect fresh public values as well as loans. Rebuild generated
headers together with their runtime. C signatures are unchanged.

## Draft 442 / contract 455 — return views of owned regions

Under [VC-005](../../core/spec/SPEC.md#vc-005), a procedure may return
windows of an allocation it borrowed from a retained owner or an
owning field. Each result names the owner. The caller regains access
after the last loan ends.

Under [VC-013](../../core/spec/SPEC.md#vc-013), a status export can
return byte and typed views. [C and C++ callers](../../core/design/packages.md#return-views-of-an-owned-region)
must keep the owner and allocation live and stationary and respect
each loan. Use the generated header and runtime from the same
compiler. Existing signatures need no edits.

[CMake builds](../../python/README.md) can select a generated worker
by its source declaration with `VIVE_PROCEDURE`. For a unit with
several public entries, `VIVE_EXPORTS` lists all of their C symbols.

## Draft 441 / contract 454 — split mutable byte regions

Under [VC-005](../../core/spec/SPEC.md#vc-005), use
[`byte_split_mut`](../../core/tests/integration/object_views/README.md#borrow-two-writable-regions)
to divide a byte view at any offset from zero through its length.
Either result can be split again or lent as a typed view.
`byte_views_mut` uses the same split before opening both tables.
Bounds and alignment checks still precede publication.
Existing callers and host signatures need no changes.

## Draft 440 / contract 453 — return typed views of byte windows

Under [VC-005](../../core/spec/SPEC.md#vc-005), a typed view returned
from a projected byte input retains its backing and its own extent.
Use [`byte_views_mut`](../../core/tests/integration/object_views/README.md#borrow-two-writable-regions)
to edit two disjoint regions of one allocation. Positions still need
their original descriptor. The source reader can check the fresh
result names of a call such as `tags, values := borrow(...) ?`.
Existing callers and host signatures need no changes.

## Draft 439 / contract 452 — borrow several bound workers

The C++20 adapter for [VC-013](../../core/spec/SPEC.md#vc-013) can
select a bound worker field for a method with no fresh results.
One interface can use these fields alongside ordinary host methods.
Regenerate the C++ header with the matching runtime to use this feature.
The C ABI and existing calls are unchanged.
[Example](../../core/tests/integration/open_interface/README.md#borrow-several-workers-through-one-receiver)

## Draft 438 / contract 451 — read native rows and batch buffer appends

Under [VC-013](../../core/spec/SPEC.md#vc-013), a granted assembly leaf
can borrow a read-only slice of plain C objects. Its length operand
counts elements. Existing grants and calling conventions are unchanged.
[Example](../../core/tests/integration/native_assembly/segments.vive)

The native optimizer can use a buffer's length as the index for a
[scalar fill or copy](../../core/design/loop-optimizer.md#copying-and-filling-typed-ranges).
The [VC-007](../../core/spec/SPEC.md#vc-007) rule for each put and the
[VC-013](../../core/spec/SPEC.md#vc-013) native interface stay the same.
If an append refuses, earlier writes remain visible. No caller migration is needed.

## Draft 437 / contract 450 — scope an inline request to one entry

Under [VC-013](../../core/spec/SPEC.md#vc-013), a package can use
`native.inline_in` to select eligible workers already compiled with
one entry. The entry can select itself. Other entries keep their
own policy. No changes to existing manifests or native callers are
needed. [Example](../../core/design/packages.md#limit-an-inline-request-to-one-entry)

## Draft 436 / contract 449 — edit an initialized cell

Under [VC-006](../../core/spec/SPEC.md#vc-006), a worker can borrow
the only item of a cell for editing. A nonzero index refuses before
dispatch. On either ordinary exit, the item keeps its edits and its
storage. [Edit an optional boxed child](../../surface/SYNTAX.md#edit-an-optional-boxed-child)

[VC-007](../../core/spec/SPEC.md#vc-007) also permits transferring the
allocation between a cell and a buffer of length and capacity one.
Existing callers and their native representations are unchanged.

## Draft 435 / contract 448 — call a C function supplied at runtime

Under [VC-013](../../core/spec/SPEC.md#vc-013), a trusted provider
can call the function designated by its first input. Its declaration
sets the native signature and the handling of the return value.
Both named and addressed functions can receive a byte view without
its count and check a returned end pointer. Existing callers stay
unchanged.
[Call a function by address](../../core/design/packages.md#call-a-c-function-supplied-at-runtime)

An edited native region can return a typed `mutview` under the same
grant. [Edit rows in place](../../core/design/packages.md#edit-typed-rows-in-place)

For [VC-002](../../surface/spec/SPEC.md#vc-002), a whole-frame call
can write an explicit edit or move. It must agree with the receiving
signature. The same call can still omit inferred modes.

## Draft 434 / contract 447 — inline through indexed edits

Under [VC-013](../../core/spec/SPEC.md#vc-013), an inline request for a
local procedure also applies to the eligible workers that select an
indexed element and pass its fields to that procedure. The checked
indices and both exits keep their meaning. No caller or manifest change
is required. [Select a helper](../../core/design/packages.md#inline-a-helper-at-its-vive-call-sites)

## Draft 433 / contract 446 — bind typed locals together and write reserved ranges

For [VC-002](../../surface/spec/SPEC.md#vc-002), a logical procedure
can introduce several lexical names with `:=`. Each initializer
supplies its own type. Ordinary tuple assignment with `=` keeps
its procedure-wide scope. [Example](../../surface/SYNTAX.md#read-both-exits-of-a-procedure)

For [VC-007](../../core/spec/SPEC.md#vc-007), a
[reserved write](../../core/std/owned-vector.md#append-or-overwrite-a-range)
overwrites an initialized range and extends the vector when needed.
A gap or insufficient capacity leaves the vector untouched. Existing callers
and native interfaces are unchanged.

## Draft 432 / contract 445 — inline selected local helpers

Under [VC-013](../../core/spec/SPEC.md#vc-013), `native.inline` accepts
a package-relative file and procedure name. It requests early inlining
at eligible local calls in speed builds. C symbol entries still select
host headers. No callers need to change.
[Select a helper](../../core/design/packages.md#inline-a-helper-at-its-vive-call-sites)

## Draft 431 / contract 444 — reuse checks when a bound reader changes

Under [VC-013](../../core/spec/SPEC.md#vc-013), a bind with unchanged
writers can validate just the new read ranges against them. A changed
writer, invalid frame or nested descriptor table gets full validation.
Existing callers and the ABI are unchanged. [Watch a changing input](../../core/design/packages.md#watch-the-arguments-that-can-change)

## Draft 430 / contract 443 — return related loans together in C++

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++ reader can
collect all the results of a borrowing export in one `get_if` call.
Callbacks can forward the result directly. Use a matching header
and C++ runtime to use this form. Existing callers and the C ABI
are unchanged. [Loan example](../../core/design/packages.md#read-a-field-without-creating-another-owner)

For an already reserved vector, [`vector_extend_bytes_reserved`](../../core/std/owned-vector.md#copy-bytes-into-a-fresh-buffer)
appends a byte view without allocating. Insufficient capacity leaves
the vector unchanged.

## Draft 429 / contract 442 — open nested records and variant arms

Under [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001) and
[VC-003](../../core/spec/SPEC.md#vc-003), a scope can edit or consume
the active arm of a nested variant. A match can borrow the same place
and read its payloads without taking them. Existing callers and Core
instructions are unchanged. [Worked example](../../surface/SYNTAX.md#edit-an-arm-of-a-nested-variant)

## Draft 428 / contract 441 — clean up variants in inline code

Under [VC-013](../../core/spec/SPEC.md#vc-013), a generated header
supplies cleanup for a variant with local fields just as it does for
a product. A missing helper could prevent C or C++ from compiling
an inline entry that drops a variant or unwinds a partially moved
record. Regenerate the header. Source signatures and the ABI are
unchanged. [Spread editor](../../core/tests/integration/packages/queue/image.vive)

## Draft 427 / contract 440 — borrow a private owner or one of its fields

Under [VC-013](../../core/spec/SPEC.md#vc-013), a shared reference to a
private owner can cross the C boundary as a read-only descriptor.
Rebuild C and C++ clients of affected entries and callbacks with the
new generated header. In explicit C signatures use `vv_read_X` for a
shared input and `vv_read_X *` for a loan result. Pass
`vv_borrow_X(&owner)` to borrow a live carrier. C++ callers can still
pass owner lvalues or forward a projected `vv_ref_X`.
[Ticket and whole-record loans](../../core/tests/integration/packages/queue/client.cc)

## Draft 426 / contract 439 — pass a private owner to a taking entry

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C or C++ status
entry can take a private mobile product, variant or fixed array. The
caller regains ownership if the original input slot is live on return.
The [ticket client](../../core/tests/integration/packages/queue/client.cc)
shows refusal, transfer, fault cleanup and repeated calls at a bound
address. Existing callers need no changes.

## Draft 425 / contract 438 — share generated byte arrays

Under [VC-005](../../core/spec/SPEC.md#vc-005), a procedure may open
immutable package data with `static bytes SYMBOL as LOCAL`. The usual
loan and bounds rules apply. Under [VC-013](../../core/spec/SPEC.md#vc-013),
the public header names the same fixed-size array for C and C++.

The [package guide](../../core/design/packages.md#compute-a-shared-byte-array-at-build-time)
explains how to name a checked initializer, how dependencies affect
rebuilds, and what stops evaluation. Existing sources and host
signatures need no changes.

## Draft 424 / contract 437 — visit selected items and receive updated byte counts

A [collection traversal](../../surface/SYNTAX.md) can specify
`over first..limit` or `over ..limit`. The bounds are absolute,
evaluated once, and only reached elements need to exist.

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C header can
[receive a byte count by address](../../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header).
The new counts are ordinary word results. The [native client](../../core/tests/integration/packages/header/client.c)
covers signed status and an incomplete write. AArch64 instruction
workers now use each compiler's target attribute syntax.

[Reserved insertions](../../core/design/packages.md#keep-private-state-between-c-or-c-calls)
can return a refused item to the caller. A release build can substitute
a single checked insertion at its call site, preserving both exits.
Existing callers and their native ABI need no changes.

## Draft 423 / contract 436 — update a shared version and append without growth

Under [VC-013](../../core/spec/SPEC.md#vc-013), a thread-confined
C++20 host can [edit a sole owner or publish a replacement](../../core/design/packages.md#keep-a-version-alive-across-a-callback).
An existing shared version stays pinned through construction and
publication. The [image client](../../core/tests/integration/packages/queue/client.cc)
covers reentry and refusal.

[`vector_push_reserved`](../../core/std/owned-vector.md#choose-an-edit)
appends without growing the buffer. A full buffer returns the item.
[Scoped arguments](../../surface/spec/SPEC.md#scoped-disposal) dispose
of a temporary returned on refusal. Existing callers, ownership rules
and the native ABI are unchanged.

## Draft 422 / contract 435 — select optional AArch64 instructions at runtime

Under [VC-013](../../core/spec/SPEC.md#vc-013), a [private assembly leaf](../../core/spec/SPEC.md#native-assembly)
can name the Linux capability and compiler extension that correspond
to a target macro. CRC-32, SHA-1 and SHA-256 use their respective
capabilities. Existing source and package encodings retain their
meaning. Use this edition or later to read an archive with a new selector.

## Draft 421 / contract 434 — access packed fields of octet storage

Under [VC-007](../../core/spec/SPEC.md#vc-007), [packed fields](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place)
can use an octet array, buffer or typed view. Passing a shared reference
allows reads. An editable place can also supply writes. A selected window
must fit before its field offset is evaluated. The [native caller](../../core/tests/integration/source_forms/logical_calls.py)
distinguishes a missing window from a short field and exercises an in-place
update. No ABI or caller migration is required.

Under [VC-013](../../core/spec/SPEC.md#vc-013), a package can select a
[standard module in a subdirectory](../../core/design/packages.md#select-a-native-standard-module).
Each path component must be an identifier. A native provider still
needs the host's grant at its exact origin.

## Draft 420 / contract 433 — read octet slices and bind editable stores

Under [VC-007](../../core/spec/SPEC.md#vc-007), indexed packed reads,
field sequences and packed iteration accept a shared `slice<u8>` and
its aliases. They lower to the existing checked `slice.read`.
The [native caller](../../core/tests/integration/source_forms/logical_calls.py)
exercises unaligned offsets, both byte orders and a short final field.

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++20 receiver can
[bind a leading store loan](../../core/design/packages.md#reenter-a-store-from-a-host-method)
once for an open interface. Other loans in the same method remain
explicit. The slot and buffer clients cover refusal, nested faults and
exceptions. The C ABI is unchanged. Existing callers need no changes.

## Draft 419 / contract 432 — retain a version during a host call

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++20 host can
[retain a mobile owner](../../core/design/packages.md#keep-a-version-alive-across-a-callback)
at one address across callbacks on the same thread. A copy lends
read access. The only holder can open an edit that restores the owner
on scope exit unless a callback left a replacement in the slot.
The [image client](../../core/tests/integration/packages/queue/client.cc)
exercises a borrowed result, refused edit, replacement and exception.
Existing C, C++ and Vive callers need no changes.

## Draft 418 / contract 431 — name live fields and borrow whole rows

In a logical procedure, [`place`](../../surface/spec/SPEC.md#forward-named-places-and-select-continuations)
binds a field or the direct fields of a record. Each use resolves to
its original storage, including a forwarded argument. A
[packed-cell loop](../../surface/SYNTAX.md) can omit the index.

Under [VC-007](../../core/spec/SPEC.md#vc-007), a typed view can lend
the native bytes of an element range. The
[`view_bytes` helpers](../../core/std/primitives.md#work-with-strided-rows)
select the entire view. For generic elements the inferred requirement
[`bytePlain`](../../core/design/checked-declarations.md#resolve-generic-requirements-and-returned-loans)
applies to the whole type, so padding and restricted fields are
checked after substitution. Existing window encodings are unchanged.

The [C++ adapter](../../core/tests/integration/open_interface/README.md#bind-methods-by-name)
uses one inline constant table per interface and method list. A client
can bind a local class in a constant initializer.

[Package builds](../../core/design/packages.md#what-the-compiler-reuses)
accept `--seed-from` directly. Moving a package invalidates workers
that depend on its local C headers.

## Draft 417 / contract 430 — share host bindings and package work

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++20 host can
[bind methods by name](../../core/tests/integration/open_interface/README.md#bind-methods-by-name).
A synchronous [call scope](../../core/tests/integration/open_interface/README.md#preserve-host-exceptions)
captures host exceptions and lets Vive finish cleanup. If the operation
refuses, `invoke` rethrows the original exception. Existing explicit
bindings and the C ABI are unchanged.

[Package staging](../../core/design/packages.md#what-the-compiler-reuses)
can save a new cache with `--seed-from`. Reordered declarations can
reuse their checked frames. The native planner shares type dependencies
and repeated encodings while preserving the original recipe order.
Draft 416 package archives remain usable.

## Draft 416 / contract 429 — carry access and arithmetic rules across calls

[VC-013](../../core/design/packages.md#lend-immutable-rows) lets a
reference to a private owner lend a read-only table or a slice of
plain C elements. The host supplies initialized, immutable storage.
A table owner must also keep the bytes in each descriptor valid.
[Layout queries](../../core/tests/integration/objects/README.md#measure-storage-without-creating-it)
can measure a borrow descriptor without accessing its contents.

An [inline entry](../../core/design/packages.md#forward-a-store-from-an-inline-entry)
can lend a mutable window of an editable buffer field. The checked
worker can write the elements while the owner keeps its allocation.

[Core floating-point controls](../../core/spec/SPEC.md#native-floating-point-environment)
follow a strict caller through a separately compiled helper. A host
callback cannot change the controls seen by the next callback or
arithmetic operation. Integer-only calls retain their ambient behavior.
**Rebuild existing package archives from source.** Each worker now
declares whether it can reach a call that changes the controls.
The host ABI is unchanged.

[Surface predicates](../../surface/spec/SPEC.md#fixed-integers-and-ranges)
produce zero or one directly in a destination that admits both.
Converting a predicate to such a type cannot refuse. Its operands can
still fail. Narrowing to a domain that excludes an outcome remains
checked.

## Draft 415 / contract 428 — borrow a native allocation from its owner

[VC-013](../../core/design/packages.md#borrow-a-native-allocation)
adds an exclusive byte loan from a private allocation owner. The
declaring module needs a separate region grant. It must keep the bytes
initialized, live and exclusively available. Core checks both exit
shapes, the field selection and the loan origin.

[VC-005](../../core/spec/SPEC.md#vc-005) applies the exclusive loan
to overlapping places, including reads through in-place partitions.
If a read overlaps, end the loan first. Disjoint fields remain usable.

## Draft 414 / contract 427 — name a host method's result in C++

[VC-013](../../core/tests/integration/open_interface/README.md#name-the-result-of-a-host-method)
adds `vive::returns<Descriptor>::call_name` to the C++20 adapter.
It names the method's success payload, including spans and move-only
owners. Use it when binding a method before C++ can deduce its return
type. The C table, calling convention and checking rules stay the same.
Existing hosts and Surface callers need no edits.

## Draft 413 / contract 426 — describe fresh host results and shared execution

[VC-013](../../core/design/packages.md#return-an-owner-from-a-host-method)
lets an open host method publish a fresh owner on success. A C++
method can return the owner, a tuple of results or an optional result.
All owners must belong to the receiving package. If the method refuses,
a result is invalid or a nested edit faults, Vive releases each
initialized owner and publishes no results. A loan from the receiver
still uses `ref<T>@self`. Existing callers need no changes.

For [VC-018](../../core/design/packages.md#bind-stable-storage-once),
a local worker with one host export and fresh loans can share its
execution body across ordinary, call-site and bound entries. The
complete caller index determines whether to keep the separate source
entry. The public ABI and checks on each call are unchanged.

## Draft 412 / contract 425 — define type measures, owner transfers and static arithmetic

[VC-007](../../core/spec/SPEC.md#object-layout-and-allocation) adds
`sizeof<T>()` and `alignof<T>()` to logical Surface procedures.
Physical procedures write `type.size dst T` and `type.align dst T`.
Both resolve to word constants after type substitution. A private
record can expose its [inline footprint](../../core/tests/integration/objects/README.md#measure-storage-without-creating-it)
without granting byte access. A store contributes its descriptor.
Count external allocations and native owner wrappers separately.

[VC-013](../../core/design/packages.md#transfer-a-mobile-value-to-a-host-method)
lets an open host method take a mobile record, variant or fixed array.
The caller releases custody on success and refusal. Existing C entry
points keep their signatures. A pair of headers with incompatible
carriers for the same method now produces a native compiler error.

[VC-001 and S-LEX-001](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision)
use the same decimal tokens in standalone and mixed modules.
`static(1.0 / 3.0)` rounds each step of a closed floating expression
when the compiler knows the precision. It emits literal bits without
changing the host rounding mode or flags. Unmarked arithmetic retains
its existing rules.

## Draft 411 / contract 424 — define nested edits and mutable callback inputs

Under [VC-013](../../core/tests/integration/foreign_callback/edits.c),
a synchronous callback receives an editable scalar, array or C product
by address. A mutable typed view takes a pointer and an element count.
**Update native providers that pass an editable value by copy.**
Regenerate their headers and pass the address of exclusive, live storage.
Edits persist on refusal. Ordinary value parameters keep their ABI.

An inline [method table](../../core/design/packages.md) names the types
of every method. A method that is never called adds no disposer to the
entry's import table.

[VC-004 and VC-005](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields)
allow an edited field to sit inside several indexed containers. Each
coordinate is saved on first use. Both exits restore every resident.
Use [swap](../../core/std/owned-vector.md#exchange-two-live-values)
to install an owner and recover the old one before disposal.

A local worker that only moves values preserves any extent bound
shared by all its inputs. This lets collection code use a generic
swap without repeating [bounds checks at a merge](../../core/bench/optimizer/call-bounds/README.md).

## Draft 410 / contract 423 — describe scoped host loans

[VC-012](../../core/design/packages.md#edit-a-mobile-record-from-a-host-method)
lets a host method reenter a worker with an editable mobile record.
Use the exact original owner or open a scoped loan of a field. End
dependent borrows before closing it. Ordinary refusal preserves edits.
A nested fault invalidates the loans and propagates to the caller.

Under [VC-013](../../core/tests/integration/foreign_callback/README.md#lend-a-native-object-without-moving-it),
a synchronous callback can borrow an open interface. The host can keep
an address-sensitive object in place while Vive uses its methods and views.

Existing callers need no source changes. Regenerate package headers to
use the new loans. The [standard library](../../core/std/primitives.md)
also checks the enclosing byte range of a multidimensional signed layout.

## Draft 409 / contract 422 — support native C return conventions

A direct C leaf can name a function or macro from a host header and state how
its result selects the Vive exit. Use `value`, `nonnull`, `nullable`, `zero`,
`nonnegative` or `void` after the C symbol in Surface. Core carries this
choice in an `abi` clause. Scalar inputs and scoped byte views retain their
order. Floating inputs and `value` results preserve their raw IEEE bits.
Optional pointer hints apply only to raw words and byte addresses.

Existing declarations keep their boolean status and output pointers. Callers
and grants are unchanged. To remove an adapter, check the header types,
address lifetimes, return convention and the caller’s state on refusal.
See the [package example](../../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header).

## Draft 408 / contract 421 — describe inline ownership and loans

This edition updates VC-004 (custody), VC-005 (loans), VC-007 (value duties) and VC-013 (host interoperability).

A [host](../../core/design/packages.md#own-a-private-record-in-the-caller) can construct a mobile private aggregate in caller storage, edit it and lend it through a method. C++ owns it in `vv_val_T`. A fresh result requires a vacant destination. A read or retained edit requires the matching package disposer. Ordinary refusal preserves the owner, and an unwound edit leaves it vacant. `Deque<T>` and `BinaryHeap<T>` are mobile whenever their elements are.

A [bound callback](../../core/design/packages.md#pass-a-fresh-loan-to-a-bound-worker) can project one element of a range to a reborrow of the same type and access mode. Bindings must agree on logical inputs. A range cannot substitute for an unrelated address and integer. Inline bodies can transfer local stores through compiled workers. Rebuild consumers of the generated headers.

[Constructor ranges](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields) fill buffer and slot fields with independent, empty stores. If a later operand refuses, the constructor drops its unnamed owned temporaries. Named moves take effect at the final pack. The expanded program uses the usual Core initialization, disposal and exit rules.

If `parent` has type `ref<T>`, `&parent` lends the same object. The
child reference keeps the parent live. The [task library](../../core/std/tasks.vive)
uses this form when handing a destination arena to two workers.

## Draft 407 / contract 420 — specify ownership transfer to a host method

[Open methods](../../surface/spec/SPEC.md#vc-012) can take a
`buffer<T>` or `slots<T>` with disposable elements. After the call
begins the host owns the storage on either outcome. Use `edit` when
the caller needs to keep the owner.
[Worked example](../../core/design/packages.md#transfer-a-store-to-a-host-method)

The C table carries the descriptor address and package disposer. The
C++ receiver accepts the corresponding owner by value. Ordinary
[loan and fault rules](../../core/spec/SPEC.md#vc-012) still apply to
other arguments. The checker knows the transferred place is vacant
on either exit. Host code must honor the descriptor lifetime and
disposal requirements. Existing method declarations keep their ABI.

## Draft 406 / contract 419 — describe buffer indexing and stable key workers

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++ host can write
`pixels[i]` on a typed buffer lvalue and test a typed or opaque buffer
with `empty()`. The same ownership, range and invalidation rules apply
as for a span. [Worked example](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

Under [VC-017](../../core/spec/SPEC.md#vc-017), independent selections
in the same namespace preserve each derived key worker’s identity.
The package driver can replan a caller without visiting other exports
just to recover the names of equality, ordering and hashing workers.
[Staging times and work counts](../../python/README.md)
include `plan_workers` for diagnosing repeated visits. Checking repeated
call arguments also shares the procedure index across positions.
Existing sources and exported signatures need no changes.

## Draft 405 / contract 418 — scope temporary owners

In [framed calls](../../surface/spec/SPEC.md#transfer-a-fresh-owner),
pass a fresh owner directly to a taking parameter. If a later operand
fails or the callee returns that temporary on refusal, Core checks its
disposal. Use a named place to keep the value for a retry.

An indented body after [`using`](../../surface/spec/SPEC.md#scoped-disposal)
ends the lifetime at the next dedent. This gives a finalizer an exact
place in a sequence of calls without adding a helper. Existing calls
and flat bindings keep their signatures and behavior.

## Draft 404 / contract 417 — describe lexical disposal

In logical procedures, [`using`](../../surface/spec/SPEC.md#scoped-disposal)
registers a local for disposal on leaving its scope. Refusal restores
records and drops owners in reverse order up to the handler. Core checks
ordinary drops and keeps its existing fault policy. Search and text
routines use the same rule for temporary loans.

[Native storage providers](../../core/design/packages.md#retain-a-host-owner)
can put their definitions in a header. A worker using an allocator or
disposer includes its declaring module’s header before the first use.
The [package compiler](../../core/design/packages.md#compile-a-host-export-with-its-callees)
can give the C compiler single-field constructors and readers alongside
their callers without a placement directive.

## Draft 403 / contract 416 — document fresh loans for bound workers

Both [Core](../../core/spec/SPEC.md#vc-013) and
[Surface](../../surface/spec/SPEC.md#vc-013) expose the same optional
[bound call with fresh loans](../../core/design/packages.md#pass-a-fresh-loan-to-a-bound-worker).
Use public parameter names when the implementation uses different names.
A matching method table passes the current pointers straight to the
worker. C++ bindings for retained ranges reject temporary containers.
Keep a named owner alive or pass a fresh loan.

The host range search skips unnecessary writer moves and readers beyond
the last writer. It preserves the same modeled separation. The ordinary
C entry, grant requirements and source language are unchanged.

## Draft 402 / contract 415 — scope code labels and share common operations

[Word matches](../../surface/spec/SPEC.md#s-frame-003) can name one
code family for all their labels. `maskof` uses each selected code as
a bit position. The [standard library](../../core/std/README.md) adds
a copying byte-key lookup, geometric reservation for a total capacity
and field assignments from locals. All forms are optional.

Large [native signatures](../../core/spec/SPEC.md#borrowed-memory)
can share the same writer index across their range checks. Small loop
helpers that call a direct C provider can be compiled with their caller.
The ABI, grants, loan rules and existing source programs are unchanged.

## Draft 401 / contract 414 — lend buffers and place native helpers

An [open host method](../../core/design/packages.md#reenter-a-store-from-a-host-method)
can edit a growable buffer through its original owner. On either
ordinary exit the owner keeps the edits. A nested fault retires it.
[VC-013](../../core/spec/SPEC.md#vc-013) also lets the host name an
implementation header for a granted C provider.

Under [VC-017](../../core/spec/SPEC.md#vc-017) an inline entry can call
a private store worker without naming it in the manifest. The same
library handles storage and cleanup. Existing grants, explicit
placement choices and public call signatures still work.

[Finite BF16 narrowing](../../core/std/primitives.md) is a new library
operation. Existing conversions keep their rounding and NaN rules.

## Draft 400 / contract 413 — handle indexed calls and inline host calls

A [Surface frame call](../../surface/spec/SPEC.md#s-frame-001) can
lend fields of indexed items and branch directly on either exit.
The same [VC-004 editor](../../core/spec/SPEC.md#vc-004) restores
each item. When selection fails, the callee never runs. Once it
runs, edits survive refusal.

An [inline package entry](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller)
can call a C symbol granted by the final host. [VC-013](../../core/spec/SPEC.md#vc-013)
applies the same types and grants to both entries. Existing programs,
host bindings and stored data need no changes.

## Draft 399 / contract 412 — compose named inputs

A [Surface signature](../../surface/spec/SPEC.md#s-frame-001) can
include earlier input groups. For example, `signature Weighted(..Sample,
weight:word)` adds one input to `Sample`. It can declare its own results
and refusal outputs. A group used as an input must contain only inputs.

The [Core interface](../../core/spec/SPEC.md#vc-012) sees the expanded
names, types, modes and exits. Existing callers, native signatures and
stored values stay the same. The [example](../../core/tests/integration/source_forms/logical_calls.py)
composes two mutable banks and exercises both outcomes.

## Draft 398 / contract 411 — borrow typed ranges and visit packed rows

In an indented [Surface procedure](../../surface/spec/SPEC.md#s-frame-001),
`row := data[first,count]` borrows a shared range. Add `edit` to request
a writable one. Calls accept the same element bounds for typed views.
[Core](../../core/spec/SPEC.md#vc-007) checks the source, range, access
and lifetime. [Segments](../../core/std/borrowed-iteration.md#walk-packed-rows)
visits consecutive rows without copying or storing an offset table.

The [C++ interface](../../core/design/packages.md#pass-borrowed-ranges-from-c20)
also exposes ordinary flat entries with no adapted arguments in
`vive::borrowed`. The external symbol, C layout and calling convention
are unchanged.

## Draft 397 / contract 410 — compare integer sequences and record fields

[Surface](../../surface/spec/SPEC.md#s-frame-001) compares integer arrays
and slices with `==` and `!=`. [EqualFields](../../core/std/record_fields.vive)
uses these comparisons on the selected fields of a record. The
[Core rule](../../core/spec/SPEC.md#vc-007) infers `integer(T)` for a
generic slice and requires the same element type on both sides.
Floating-point arrays and raw record storage are outside this rule.

A C++ program can bind a [constant interface](../../core/tests/integration/open_interface/README.md#use-typed-c-methods)
to a receiver in static storage. No ABI or existing syntax changes.

## Draft 396 / contract 409 — iterate over typed items and bind host methods

[Surface](../../surface/spec/SPEC.md#s-frame-001) can bind a copied
item with `for item in rows` or borrow it with `for item in &rows`.
A leading index is optional. The indexed read and loan rules from
[VC-005](../../core/spec/SPEC.md#vc-005) still apply.

The [C++ callback adapter](../../core/tests/integration/open_interface/README.md#use-typed-c-methods)
maps spans, references and multiple results to the existing
[VC-013 ABI](../../core/spec/SPEC.md#vc-013). A method that can throw
needs a host exception handler. Existing programs need no changes.

## Draft 395 / contract 408 — call borrowed workers

A host can lend a [list of open interface descriptors](../../core/tests/integration/open_interface/README.md#call-a-list-of-workers)
as `slice<I>`. A method can lend another descriptor by reference or
slice on success, including one of its own interface type. The lender
and edit rules from [VC-005](../../core/spec/SPEC.md#vc-005) still
apply. [VC-012](../../core/spec/SPEC.md#vc-012) and
[VC-013](../../core/spec/SPEC.md#vc-013) cover the native table and
its lifetime. Existing callers need no source changes. Regenerate
both sides of a table when changing its methods.

In a [package](../../core/design/packages.md#compile-a-host-export-with-its-callees),
`native.separate` accepts a `file.vive#worker` selector. It can keep
one implementation in a separate unit even when both local callers
are in the same file. This leaves the public ABI unchanged.

## Draft 394 / contract 407 — initialize a whole typed place

An indented [Surface assignment](../../surface/spec/SPEC.md#s-frame-001)
can use `..0` when the destination supplies the type. The same
[VC-007 operations](../../core/spec/SPEC.md#vc-007) check each
field and repeated element. [`EmptySlice`](../../core/std/coverage/SLICE.md#start-with-an-empty-slice)
uses a local array to lend a zero-length slice. Its lifetime follows
[VC-005](../../core/spec/SPEC.md#vc-005). Existing sources and
native interfaces need no changes.

## Draft 393 / contract 406 — borrow shared results from a host method

[Open interfaces](../../core/tests/integration/open_interface/README.md#borrow-from-the-receiver)
can return a typed reference, slice, byte table or storage handle
borrowed from the receiver on success. [VC-005](../../core/spec/SPEC.md#vc-005)
tracks the lender through calls. [VC-012](../../core/spec/SPEC.md#vc-012)
and [VC-013](../../core/spec/SPEC.md#vc-013) cover the host table and
native access. The provider keeps the data alive and immutable until
the last loan ends. [`vector_push_slice`](../../core/std/owned-vector.md#copy-a-typed-slice)
keeps an owned copy when the data needs to outlive the loan.
Existing methods keep their signatures. Rebuild both sides of a
table when you add a method or change its result type.

## Draft 392 / contract 405 — insert a new owner at a reserved index

[`state_insert`](../../core/design/packages.md#keep-private-state-between-c-or-c-calls)
takes an item on both ordinary exits under
[VC-005](../../core/spec/SPEC.md#vc-005) and
[VC-006](../../core/spec/SPEC.md#vc-006). If a reserved slot is vacant,
it becomes the new owner. An occupied or out-of-range slot refuses
and the worker drops the incoming item. Earlier insertions remain
live. Callers that need the item back can continue to use `slots.put`.
No existing declaration or ABI changes.

## Draft 391 / contract 404 — keep generated acquisitions in scope

[`static expand`](../../surface/SYNTAX.md#build-a-record-that-owns-several-collections)
inserts each row in the enclosing procedure scope under
[S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001).
`static for` keeps one scope per row. `AcquireAll` uses the enclosing
scope so a later refusal releases earlier acquisitions in reverse order.
Each expansion has the ordinary [VC-005](../../core/spec/SPEC.md#vc-005)
ownership and [VC-006](../../core/spec/SPEC.md#vc-006) exit rules.

A worker can [edit an open record](../../surface/SYNTAX.md#parameter-access-and-writeback)
in place when the checked frame reserves its field slots during the edit.
Both exits preserve the same field values as explicit unpack and pack.
Existing sources and caller signatures need no changes.

## Draft 390 / contract 403 — copy borrowed ranges and edit residents in place

The [vector library](../../core/std/owned-vector.md#copy-a-typed-slice)
can create, extend or replace a vector from an independent slice
under [VC-005](../../core/spec/SPEC.md#vc-005). It can also append
borrowed bytes. [VC-006](../../core/spec/SPEC.md#vc-006) still requires
both ordinary exits of a resident edit to return the selected item.
The native worker can lend a buffered item in place and dispose of
the other items if the call faults.

Checked conversions and zero initializers keep their
[VC-001](../../core/spec/SPEC.md#vc-001) meanings. The
[copy planner](../../core/design/loop-optimizer.md) can retain the
last loaded value across a bulk transfer. Existing callers, native
layouts and package manifests need no changes.

## Draft 389 / contract 402 — check generated cases and edit nested owners

An indented [Surface match](../../surface/spec/SPEC.md#s-frame-001)
can mix written and generated arms. [VC-003](../../core/spec/SPEC.md#vc-003)
checks the complete set of variant cases and names missing alternatives.
Nested [resident edits](../../core/spec/SPEC.md#vc-006) can follow a
chain of buffers and sparse tables without copying their rows. Existing
callers and native layouts are unchanged.

## Draft 388 / contract 401 — move an item without moving its store

[VC-006](../../core/spec/SPEC.md#vc-006) allows a resident handler to
take another input on success if refusal returns it. The resident
stays live on both exits. [S-FRAME-001](../../surface/spec/SPEC.md#s-frame-001)
adds sparse indexed field access and infers fresh destinations of
copies, payloads, borrows and takes. Indented interface methods
share the file's signatures and place defaults.

Under [VC-013](../../core/spec/SPEC.md#vc-013), a host can receive
a copyable private value and pass it back by shared reference.
[VC-017](../../core/spec/SPEC.md#vc-017) allows inline helpers to
return shared store references. Existing exported layouts are unchanged.

## Draft 387 / contract 400 — inspect cases and size tables from declarations

[VC-001](../../core/spec/SPEC.md#vc-001) and
[S-FRAME-003](../../surface/spec/SPEC.md#s-frame-003) give visible
variant cases zero-based ordinals. Read the active case through a
shared reference or a value, and use the case count in a fixed array
dimension. Reordering cases changes their ordinals. Existing record
fields, explicit codes and C layouts keep their meanings.

## Draft 386 / contract 399 — lend typed payloads from private buffers

[VC-013](../../core/spec/SPEC.md#vc-013) admits disposable, loan-free
residents in dense host buffers. A C++ caller can hold the buffer
and [borrow a single active payload](../../core/design/packages.md#borrow-a-variant-payload-from-an-opaque-buffer).
Existing span and C handle interfaces are unchanged.

## Draft 385 / contract 398 — transfer responsibility for a host handle

[VC-001](../../core/spec/SPEC.md#vc-001) and
[VC-013](../../surface/spec/SPEC.md#vc-013) let a private record
name the C function that consumes its token on disposal. A new
[standard library operation](../../core/design/packages.md#retain-a-host-owner)
installs or replaces an indexed value and returns it on refusal.
Existing declarations and C entry points need no changes.

## Draft 384 / contract 397 — group inputs and initialize nested records

[VC-001](../../core/spec/SPEC.md#vc-001) and
[VC-017](../../surface/spec/SPEC.md#vc-017) allow one edit or move marker
for consecutive places in a logical call. The constructor range `..0`
can initialize a nested numeric record or a fixed array.
[VC-013](../../core/spec/SPEC.md#vc-013) gives each C++ buffer and
slice adapter one address. Remove any explicit template arguments on
the adapter itself. Ordinary callers and the C ABI stay unchanged.

## Draft 383 / contract 396 — declare the fields of a typed place

Under [VC-001](../../core/spec/SPEC.md#vc-001) and
[VC-017](../../surface/spec/SPEC.md#vc-017), `let ..result` introduces
vacant locals from a visible record. It uses each field's declared
type and takes no ownership. The [collection example](../../surface/SYNTAX.md#build-a-record-that-owns-several-collections)
shows acquisition, refusal cleanup and transfer with `pack`.
Existing callers need no changes.

## Draft 382 / contract 395 — preserve header selection in C++ templates

Under [VC-013](../../core/spec/SPEC.md#vc-013) and
[VC-017](../../surface/spec/SPEC.md#vc-017), a C++ host can pass a
[typed entry](../../core/design/packages.md#pass-an-export-to-a-c-template)
to a callback or use it inside a function template. Plain function
addresses keep their current linkage. No caller migration is required.

## Draft 381 / contract 394 — read integer fields and share ordered operations

[VC-001 in Core](../../core/spec/SPEC.md#vc-001) and
[Surface](../../surface/spec/SPEC.md#vc-001) allow a typed read to widen
when every source value fits. Existing explicit conversions remain valid.
Keep the cast when it determines the type of a new local or an operation.

Under [VC-012](../../core/spec/SPEC.md#vc-012) and
[VC-017](../../surface/spec/SPEC.md#vc-017), a package can publish
named templates. A [field visitor](../../surface/SYNTAX.md#visit-and-copy-record-fields)
can select the declared order or an explicit list. Bodies still lower
to ordinary checked operations. Existing call signatures and native
layouts are unchanged.

## Draft 380 / contract 393 — bind open host methods by name

[VC-013 in Core](../../core/spec/SPEC.md#vc-013) and
[Surface](../../surface/spec/SPEC.md#vc-013) now expose the ordered
method names of an open interface in its C header. A host can
[derive a table or argument list](../../core/tests/integration/open_interface/README.md#bind-methods-by-name)
from the checked declaration. Existing ABI layouts, call behavior
and explicit host bindings stay valid.

## Draft 379 / contract 392 — lend inline records and arrays to typed workers

[VC-005 in Core](../../core/spec/SPEC.md#vc-005) and
[Surface](../../surface/spec/SPEC.md#vc-005) now allow a plain C product to
lend one element and a fixed array can lend all its plain elements
to a synchronous typed view. Use the complete array type to lend
the array as one element. This lets [one loop](../../surface/SYNTAX.md#share-an-update-between-a-record-and-a-borrowed-row)
handle a record, a fixed array, a buffer or an existing view.
Existing callers need no changes.

## Draft 378 / contract 391 — generate workers from imported codes

Under [VC-012](../../core/spec/SPEC.md#vc-012) and
[VC-017](../../surface/spec/SPEC.md#vc-017), top-level loops and
`static codes` can read authored groups through source imports and
resolved groups in package headers. Each consumer owns the workers
it generates. [One list can serve several compilation units](../../core/design/packages.md#compile-a-host-export-with-its-callees).
Existing callers need no changes.

## Draft 377 / contract 390 — read through nested storage in inline entries

[VC-013](../../core/spec/SPEC.md#vc-013) and
[VC-017](../../surface/spec/SPEC.md#vc-017) distinguish the layout of a
storage descriptor from that of its elements. An inline reader can
[inspect a deque inside a store](../../core/tests/integration/packages/queue/lib.vive)
without requiring a header declaration for every type it owns.
Existing callers need no changes.

## Draft 376 / contract 389 — read and lend package stores

Under [VC-005](../../core/spec/SPEC.md#vc-005),
[VC-013](../../core/spec/SPEC.md#vc-013) and
[VC-017](../../surface/spec/SPEC.md#vc-017),
[inline entries](../../core/design/packages.md#forward-a-store-from-an-inline-entry)
can read store metadata and borrow residents through a shared handle.
An [open host method](../../core/tests/integration/open_interface/README.md#reenter-a-package-with-a-store)
can reenter the package with the same editable store. A nested fault
that disables that handle propagates even if the host reports success.

Existing callers need no source changes. Build new entries with the
matching header, runtime and library. Older compilers reject these
method arguments and header operations.

## Draft 375 / contract 388 — lend typed storage to workers and hosts

A [view-taking worker](../../surface/SYNTAX.md#share-an-update-between-a-record-and-a-borrowed-row)
can borrow a buffer's initialized elements. One call can edit fields
of one resident or select a resident from each of several stores.
[VC-005](../../core/spec/SPEC.md#vc-005) keeps the loans scoped to
the call.

Under [VC-012](../../core/spec/SPEC.md#vc-012),
[VC-013](../../core/spec/SPEC.md#vc-013) and
[VC-017](../../surface/spec/SPEC.md#vc-017),
[native callers](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)
can own buffers and receive shared references or slices on success.
[Open methods](../../core/tests/integration/open_interface/README.md)
can edit unrestricted C products and typed views. Edits made before
an ordinary refusal persist. The host must keep borrowed data alive.

Existing callers need no source change. Ship the header with its matching
library. An older compiler cannot import an archive that uses the new
buffer loans or editable method slots.

## Draft 374 / contract 387 — forward slot stores from inline exports

Under [VC-013](../../core/spec/SPEC.md#vc-013) and
[VC-017](../../surface/spec/SPEC.md#vc-017), a C or C++ inline entry can
[forward a live store](../../core/design/packages.md#forward-a-store-from-an-inline-entry)
to a compiled worker selected by `[native].local`. Link the matching
library for its worker and disposer addresses. The [queue example](../../core/tests/integration/packages/queue/lib.vive)
keeps the store live on success and refusal and checks the handle even
when it skips the worker. Existing callers need no migration.

## Draft 373 / contract 386 — construct fields from their declarations

A [Surface constructor](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields)
can use one `..` to supply matching names or a literal such as `..0`
to fill the omitted fields. Each operand retains its normal type and
ownership checks under VC-004 and VC-007. Existing programs, Core
instructions and host interfaces need no changes.

## Draft 372 / contract 385 — bind a stable table of byte regions

Under [VC-013](../../core/spec/SPEC.md#vc-013), a C++ caller can
[bind a `slice<bytes>`](../../core/design/packages.md#bind-stable-storage-once)
for repeated calls. Keep the table and every row's address and length
fixed while bound. Reset before replacing a row. The bytes can change
between calls. Ordinary entries and existing callers keep their contracts.

## Draft 371 / contract 384 — share a reader across arrays, slices and views

Under [VC-005](../../core/spec/SPEC.md#vc-005), a live `slice<T>` can
lend a shared `view<T>` for one call when every bit pattern of the
scalar `T` is valid. Existing callers and host signatures need no
changes.

## Draft 370 / contract 383 — share declarations and reuse call storage

- A [static declaration loop](../../core/design/packages.md#generate-declarations-and-calls-from-the-same-rows) can use a code family defined earlier in the file. The same names or column tuples can drive worker declarations and calls.
- A [generic constructor](../../surface/SYNTAX.md#read-both-exits-of-a-procedure) can put an owned aggregate directly in a fresh result place, including through a matching type alias. Both exits preserve their declared behavior.
- C++20 callers can [watch changing addresses and counts](../../core/design/packages.md#watch-the-arguments-that-can-change) and reuse the other arguments of a bound call. An invalid replacement skips the worker.

These changes affect VC-001, VC-004, VC-007, VC-013 and VC-015. They require no changes to existing programs or host signatures.

## Draft 369 / contract 382 — repeated native calls and aligned storage

- A C++ caller can [bind stable ranges](../../core/design/packages.md#bind-stable-storage-once) to a status export and supply only the changing values on each call. The frame borrows storage. Reset it before resizing or releasing that storage and bind again before use.
- [Optional payload alignment](../../core/tests/integration/allocators/README.md#align-a-fresh-payload) also applies to fresh zero-filled buffers and word owners. The aligned path writes every byte at allocation time. A resize can lose the extra alignment.

These native options affect VC-013. Existing source and ordinary host signatures need no changes.

## Draft 368 / contract 381 — updating fields and elements

- An [indexed edit argument](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields) can name the resident or one of its fields. A call can update several disjoint places in that resident. The ordinary Core callback governs refusal and fault.
- [Compound assignments](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision) can update dotted and indexed places. Each index runs once. A failed operation leaves the destination unchanged by that operation.
- [Static families](../../surface/SYNTAX.md#share-an-update-between-a-record-and-a-borrowed-row) accept an indexed place such as `rows[i]`. Each occurrence in the body selects the place anew. Direct field writes through a mutable view take effect as they execute. Use the [resident callback](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child) when the view must skip writeback on fault.

The independent [source reader](../../core/design/checked-declarations.md#check-proof-coverage) replays the saved coordinates of compound updates and the callee, ordered arguments and exits of supported indexed edit calls. It reads complete [indented record and resource declarations](../../core/Vive/Compiler/Correspondence/Sources.lean), so wrapping a field group onto a new line preserves its visibility in a logical procedure.

These additions to S0 affect VC-001, VC-004, VC-005 and VC-007. Existing callers, Core operations and native interfaces need no changes.

## Draft 367 / contract 380 — selected source typing, package layouts and mutable map traversal

- Opening an anchored position by unpacking a product or consuming a variant requires its actual descriptor to be live. A projected descriptor such as `box.data` can serve as the anchor when it remains live. Rechecking used to accept a stale descriptor after repacking its parent. Extract the position while its descriptor is still available. A loan of `x` also protects `y` if both names designate the same stored field. End the loan before writing through an alias. SSA retains the original read permissions when allocating physical homes. [Place index](../../core/Vive/Core/Check/PlaceLoans/Paths.lean) · [Source typing](../../proofs/lean/ViveProofs/Typing/Producer/IssuedProjection.lean)
- Package linking checks the combined record catalogue before installing any workers. If `A` contains `B` from an earlier dependency and a separately built `B` contains an earlier `A`, linking the two newer records together diagnoses `cyclic record layout: A, B`. Select compatible dependency editions or introduce indirection to break the inline cycle. The layout proof covers inputs acquired from source and validated archive transport, with representability of the required final physical types. [Catalogue and native layout](../../proofs/lean/ViveProofs/Packages/NativeLayout/Validated.lean)
- For every successful `Compiler.fromFiles` and `specializeRoots`, `IssuedProjection.workers` proves that every selected concrete worker with a body admits a declarative `WellTyped` annotation and `Typing.certify` succeeds. `prepared` gives the single-root result. The compiler supplies its embedded key-template headers by construction. The proof derives the grants, slot permissions, descriptor liveness, actual SSA operands and selected callable interfaces from admission. [Universal source typing](../../proofs/lean/ViveProofs/Typing/Producer/IssuedProjection.lean)
- The `renderedRelease` reader locates managed drops in emitted C across the 18 service profiles. Given a correctly sized worker history, a represented live receiver, the parsed runtime and matching initial ledgers, it relates the next PC, released payload, receipts and capacity to the Reference step. The `BufferEnd` reader separately checks complete labeled `buffer.put` and `buffer.take` instruction blocks. It relates the physical backing, initialized element prefix and published operand on success and refusal. [Managed drop](../../proofs/lean/ViveProofs/ABI/Resources/Sites/Step.lean) · [Buffer endpoints](../../proofs/lean/ViveProofs/Renderer/BufferEnd/Step.lean)
- The ordered library proof follows a full mutable map iterator from allocation through ticket replacement and close. Its two paths traverse the residual rank interval from either end. A successful step removes the exact resident payload and leaves the slot vacant. Putting a value through the ticket restores the same key and slot and preserves both paths and the balanced tree. Closing releases the paths and returns the current map. The remaining count is exact in the full-map mode. [Iterator](../../proofs/lean/ViveProofs/Libraries/BTree/Mutable/Reader.lean) · [Replacement](../../proofs/lean/ViveProofs/Libraries/BTree/Mutable/Put.lean) · [Original public declarations](../../proofs/lean/checks/Ordered.lean)
- `IssuedProjection.forced` extends declarative typing and successful typing certification to every local worker from forced `lowerKeys` after ordinary `Compiler.fromFiles` admission. This includes the recheck, scoped names and pruning. `Execution.Produced.forced_files` derives the Reference metadata using the structural-key library witness. For an assembly-free prepared image, `Execution.Domains.run_issued` connects the public host runner to lexical execution and its result under the stated host and provider conditions. [Selected typing](../../proofs/lean/ViveProofs/Typing/Producer/IssuedProjection.lean) · [Reference metadata](../../proofs/lean/ViveProofs/Execution/Source.lean)
- The C0 reader recovers the original physical header and body rows of a direct procedure from a successfully loaded source module. It follows the procedure into the compiler’s checked declarations. Its full grammar derivation uses explicit row and parameter conditions. [Physical procedure reader](../../proofs/lean/ViveProofs/CoreSyntax/StorageOp/Original/Reader.lean)
- The aggregate C reader follows a `uint32_t` local holding the low 32 bits of a word computed at its original width. A widened read with a 32-bit mask agrees with the full expression after masking. The statement composes with provider calls and aggregate projections. The value export reader also recognizes selected literals in tuple results. These extensions cover the W64 demux reader and QSV tuple exports after local narrowing. [Aggregate expressions](../../core/Vive/C/Mapped/Worker/Expressions.lean) · [Tuple export reader](../../core/Vive/Compiler/ValueABI/Rendered.lean)
- The mutable deque contracts follow ownership of the original ring and the sequence of resident values through traversal and replacement. The resource termination reader derives word-input roles from their declared types and checks public collection postconditions. [Deque](../../proofs/lean/ViveProofs/Libraries/Authored/MutableRing.lean) · [Resource contracts](../../proofs/lean/ViveProofs/Ownership/Termination/Models/Client.lean)
- A successful finite survey identifies exactly the reachable result packets and final memories under every admissible schedule and stateful provider with replies in the specified alphabet. With an available reply at each poll, the measured maximum gives the least uniform deadline in turns. The survey checks that each queried tape covers every required reply. [Provider alternatives](../../proofs/lean/ViveProofs/Scheduling/Admission/Dynamic/External/Alternatives/Survey.lean)
- Framed-source interpretation retains the two written binders and original sequence for indexed traversal. It recognizes the separate packed-value binder and tested calls with typed slice windows. [Range syntax](../../core/Vive/Compiler/Correspondence/Framed/RangeSyntax.lean)
- The shared-cell reader relates retained method calls to typed emitted workers and runtime transfers, carrying the caller operands, represented live payload and count observation into its execution scenario. [Shared cells](../../proofs/lean/ViveProofs/Protocols/Sync/Transfers.lean)
- For grouped record fields, the grammar uses the positional field-name rule from the production reader. A repeated leading modifier in `record Cursor order order key:word` is invalid. A name after a first field and a final name immediately before its colon may be spelled `order`, as in `order left order right:word` and `order order:word`. [Surface grammar](../../surface/spec/grammar.ebnf)

### Maintenance of optional coverage readers

The optional synchronization, dialogue and exchange readers compare each symbolic frame with the selected worker’s parameter count before following its instructions. This applies to both a root and a nested scheduled method. A mismatch previously caused bounds diagnostics on stderr during a successful coverage query. [Joined worker](../../core/Vive/C/Sync/Joined/Plan.lean) · [Nested method](../../core/Vive/Core/Reference/Library/Transfer/Body.lean) · [Lock](../../core/Vive/C/Sync/Lock/Typed/Comparison.lean) · [Exchange](../../core/Vive/Core/Reference/Library/Transfer/Exchange.lean)

The interpreted graph retains a source row for every instruction. Expanding a structural key can append instructions to prepare operands and issue a call. Each inherits the original instruction’s source row, using the declaration site if a generated instruction lacks a row. The service reader uses that row to identify the call. `Original.body_size` gives the exact row count in the reconstructed worker. [Expansion](../../core/Vive/Compiler/Correspondence/Recipes.lean) · [Locations](../../core/Vive/Compiler/Correspondence/Origins.lean)

At `4d4aeab176`, querying `coverage FILE --entries` on the 5,261 original files from `39d12f0573` produced 32,390 standalone procedure reports and 873 bounds diagnostics in 359 files. The frame mismatches accounted for 841 diagnoses. The remaining 32 came from generated key calls in three services. The tooling checks exercise a nested call with distinct arities and a service with generated keys, with Lean panics made fatal. [Reader regressions](../../core/tests/integration/tooling/inspection.py)

## Draft 366 / contract 379 — confined child storage, aggregate publication and ordered set algebra

- VC-003 and VC-005 require a writable destination for a buffer, cursor or sparse-slot take. Unpacking a record can vacate its logical slot while a reference still borrows its physical storage. Reusing that vacancy for a take had returned the original 42 in Reference and the replacement 99 under both GCC and Clang. Take the replacement into a fresh place or end the loan first. SSA preserves the bound slots that justify a disjoint `buffer.reverse_range`. [Regression](../../core/tests/unit/CoreTyping.lean) · [Permission rule](../../core/Vive/Core/Check/SlotEffects.lean)
- VC-005 and VC-007 confine implicit calls to the authored operands of a child worker. A worker lent only the left child `[0,1)` could call `whole ?` with omitted operands and pass the hidden whole buffer to an ordinary callee. Reference and C both changed the sibling’s value from 5 to 99. A target taking a corresponding child can still receive that child by its authored position, including through an alias. To read the child in an ordinary call, bind `slice.view` and pass the view explicitly. Hidden backing and coordinate slots are inaccessible to the implicit prefix. [Binding proof](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Children/Implicit.lean)
- VC-002 recognizes a refusal suffix as a complete continuation. `eq a a -> ?` previously passed if the body declared a label named `else`. Write `eq a a ?` for propagation or `eq a a -> first second` to branch. The compiler diagnoses a malformed arrow at the instruction site. Structured calls may still select a procedure named `else`. [Syntax checks](../../proofs/lean/checks/CoreSyntax.lean)
- S-RECORD-001 and S-MODULE-023 allocate distinct physical argument and result labels when a parameter named `result0` or `x_1` shares a name with a generated result or record lane. A split exit can intentionally reuse a compatible field and place its last component after a different live slot. The producer now applies each range and tag guard to the actual slot. A legal provider result of 7 previously failed a guard at word 3. In the corrected layout, 7 succeeds and 42 fails at word 4. [Slot allocator](../../core/Vive/Surface/Package/Slots.lean) · [Split ABI](../../core/Vive/Surface/Package/ABI/Split.lean)
- VC-005 and VC-007 admit an indexed resident reference such as `&rows[i].samples[j]`. Each index is evaluated once in order, and failure stops before the following index. Returning the reference requires its declared origin. For `reader.weight(input)?`, explicit qualifications take priority, then the receiver type’s procedure, then its visible interface binding. Ambiguous or unconstrained receivers require the explicit interface name. Pass `edit` or `move` in a qualified call for a mutable or consuming receiver. If a generic inner call returns one value, a known formal of the outer call can determine its missing type arguments, as in `visit(byte_view(data)?)?`. [Surface rules](../../surface/spec/SPEC.md)
- VC-012 lets a fixed array dimension use `Color.len` for the number of visible family members or `Color::Blue` for one assigned value. `Family_column[row]` can borrow the original literal of a byte column with a single checked index. A visible place or numeric table takes precedence. Transitive imports carry the family that defines each indexed column, including its integer type, floating conversion or exact bytes. [Family examples](../../core/design/packages.md#attach-attributes-to-named-codes)
- VC-017 emits each independent C export’s function and provider declarations. An earlier per-export header guard could hide a distinct provider catalogue or conflicting public declaration in the second header. Per-type guards still permit repeated compatible definitions. Regenerate the headers to make both sets of prototypes visible. [Export producer](../../core/Vive/C/Export.lean)
- VC-014 connects all four set operations to their complete ordered enumerations. Under two valid degree-five trees with one stable key projection, union, intersection, difference and symmetric difference yield each requested equivalence class once, in strict order, with the key borrowed from an original resident. The proof covers skewed lookup, a pair of merged traversals and the special endpoint cases. Cloning retains the remaining classes and bounds. The hint words enclose the actual remaining count when the sum of the original sizes fits a word. [Selected histories](../../proofs/lean/ViveProofs/Libraries/BTree/Algebra/History.lean)
- VC-018 links a braced procedure to the complete authored name at its declaration. The editor keeps its originating source span through physical projection. [Name index](../../core/Vive/Editor/Index.lean)
- VC-014 proves the owning candidate and resident contracts of `btree_entry`, `btree_entry_recover_key` and both ticket closes. Ordinary entry disposes of the incoming key on a hit, and recovery gives it back. Restoring an occupied ticket preserves the balanced structure and replaces exactly its resident value. With both membership queries, the original catalogue checks 99 public B-tree methods at owning type arguments. [Selected entry](../../proofs/lean/ViveProofs/Libraries/BTree/Entry/Ticket/Recover.lean) · [Close](../../proofs/lean/ViveProofs/Libraries/BTree/Entry/Ticket/Close.lean)

## Draft 365 / contract 378 — scoped provider permissions, projected operands and ordered set relations

- VC-007 checks each `call.permit` selector against its authored resource across exclusive slice lowering. A leading child expands into a backing slot, offset and count, shifting a following `fd` from position 1 to 3. With inputs `child,fd,spare,gate`, the previous check could permit `read@gate` for a provider reading `fd`, or permit `read@fd` for a read on the hidden length. Name the resource the provider actually reads. With two leading children, `read@2` and `read@fd` both authorize the original `fd`, now at slot 5. Child names grant no authority on the hidden backing or coordinates. [Selector proof](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Children/Lowering.lean)
- VC-005 and VC-007 retain formal operand boundaries in generated exclusive-child and resident editor adapters. A split callback with an operand named `else` previously failed as a malformed continuation, and a resident editor whose first operand was `with` lost that operand. Both names now bind at their declared positions. A typed or aliased loan returned into a logical place binds through its resolved type and declared origin. [Generated adapters](../../core/Vive/Core/ExclusiveSlices.lean) · [Returned loans](../../core/tests/integration/object_views/README.md)
- VC-017 checks a granted provider symbol against the actual C typedefs of the selected worker and the shared runtime. A provider named `vv_obj_w` taking a `record w repr C` previously passed export and failed in the C compiler because the two declarations shared a name. Choose a distinct provider symbol and rebuild the declaration and its implementation together. Only names present in the selected layout or runtime participate in this check. [Symbol check](../../core/Vive/Core/Native/ProviderSymbols.lean) · [Coherent prototype catalogue](../../proofs/lean/ViveProofs/Renderer/Objects/Providers/Catalog.lean)
- VC-012 supports `static codes` in indented source. A column schema precedes literal rows and nested iteration over earlier same-file families or explicit rows. With `order by name`, the compiler sorts the final member names lexically before assigning dense tags, emitting the C header or building a byte lookup. Duplicate member names are rejected. [Combining code families](../../core/design/packages.md#derive-a-lookup-from-several-code-families)
- VC-003, VC-005 and VC-009 specify projected places for typed `copy`, `save`, `restore`, `views` and the four slot-based channel operations. The C0 grammar now derives `save box.part 73` and `restore out box.part ?` under their existing bank-operand and edge rules. [Grammar reader](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/StorageProc/Request.lean)
- VC-014 certifies the 25 shared set range and map/set iterator methods. A borrowed key, value or pair comes from the original resident at the chosen end. A clone has independent path storage, and the count of a sized iterator is exactly its unread interval length. Subset, superset and disjointness use the declared key projection. The selected Reference proof includes endpoint shortcuts, probing the smaller set when its size is at most one sixteenth of the other, and a merge otherwise. Refusal occurs at a denied path grant. The original public catalogue checks 86 requests at owning types, assuming valid balanced trees. [Shared histories](../../proofs/lean/ViveProofs/Libraries/BTree/Shared/Method.lean) · [Set relations](../../proofs/lean/ViveProofs/Libraries/BTree/Relations/Query.lean)
- S-RECORD-001–005 and S-OUTCOME-008 locate every field and variant alternative in the actual Surface lowering. Given operands of the declared widths, construction produces the correct tag, payload and padding, and projection recovers the named field vector. The unique representation follows from an acyclic loaded declaration graph. [Field projections](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Projection.lean) · [Construction](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Constructors.lean)
- VC-015 identifies the selected SSA home of an argument or result across visits to a join. The per-visit proof relates the dynamic interpretation after renaming and aliasing to the original operand. The issued C proofs also compose the range and drain workers selected in one translation unit. [Selected name](../../proofs/lean/ViveProofs/Optimization/Naming/Dynamic/Chosen.lean)
- VC-018 resolves file-private package procedures at their own declarations. With private `h` bodies in two source files, navigating from either caller selects that file’s definition, including through a path alias. [Editor integration](../../core/tests/integration/tooling/project_lsp.py)
- VC-009 and VC-010 connect service options to native allocation policy, reconstruct bank receipts from the linked journal and track the owner of a transaction through scheduled service instructions. Each reader exposes the parsed service profile and its runtime assumptions. [Option reader](../../core/Vive/C/Service/Runtime/Configuration/Policy.lean) · [Receipts](../../core/Vive/C/Service/Runtime/Receipts/Collect.lean) · [Transaction history](../../core/Vive/C/Service/Body/Scheduling/Transactions/History.lean)
- VC-012 exposes `Family.len` as the number of declared code members. Sparse families count their members and projected families count their final rows. A visible local value shadows the family. [Family expressions](../../surface/spec/SPEC.md)
- VC-004 and VC-005 add `byte_view<Row>(data)?` and `byte_view_mut<Row>(data)?` for borrowing complete native rows from shared and editable bytes. `rows.stride` is the padded byte width determined at specialization. Opening checks alignment and refuses a trailing partial row. Empty input supplies zero rows. [Implementation](../../core/std/byte_views.vive)

## Draft 364 / contract 377 — borrowed windows, parallel grants and owner exchange

- VC-003 and VC-015 move the entire owner descriptor on exchange. The previous fieldwise C swap moved the data and length while leaving the issuance flag, bank and epoch at the preceding slot. An observed reverse reported the previous occupant’s bank and epoch. Rebuild affected native workers. A linked service exchanges two owners, reads the first value and checks the release order. The drain proof reads the emitted leaf transfers, nested calls, endpoints and early close. [Service case](../../core/tests/integration/linked_calls/exchange-owner.vive) · [C drain reader](../../core/Vive/C/Compaction/Drain/Reader.lean)
- VC-007 and VC-009 check explicit `parallel` grants against the gate’s actual partition. A gate with a left sender and a right receiver accepts `parallel send | receive @rx` and rejects `parallel send @rx | receive`. The earlier checker silently discarded a misspelled, repeated or conflicting marker. Remove a stale marker to infer that class from the worker signatures, or assert the matching selector once. Direct calls with expanded `%Frame` operands and joined provider adapters retain slots named `with` or `else`. [Parallel rules](../../proofs/lean/ViveProofs/CoreSyntax/Protocol/Parallel/Admission.lean)
- VC-004 and VC-005 let a synchronous call borrow an inline array as `slice<T>`, an array of fully representable scalars as a typed view, and octets as bytes. A shared record can lend a nested buffer. `scan(rows[i].samples[first,count])?` evaluates each index once per argument and checks the window in elements before entering the callee. Byte windows count bytes. A window counts as a place for complete-frame forwarding, including a physical call from a logical body. Distinct editable fields can lend separate arrays. The temporary descriptor stays within the call, and the lender retains completed edits on refusal. Use a source-level argument to request the compiler’s materialization and restoration. [Call cases](../../core/tests/integration/object_views/access.vive)
- VC-007 and VC-014 expand `..Sample` in a parenthesized input list using the earlier same-file signature’s typed places in declaration order. `for i, item in rows` captures the length once and reads the current element before each body. `for i, value in data.u24be` visits complete three-byte cells. An explicit indexed assignment publishes an edit. [Signature substitution](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean) · [Logical calls](../../core/tests/integration/source_forms/logical_calls.py)
- VC-012 accepts a visible positive code value as a fixed array dimension. A column such as `cost:u16=40` supplies that value for every row, with only varying cells written in the body. `nameof(row.stats.mean)` supplies the literal `mean` after checking the field path. `nameof(Color, tag)` evaluates the tag once and returns the exact member spelling, refusing a missing value. A declared callable or constructor takes precedence. Nested declaration loops can instantiate a family, with inner bindings shadowing the outer row and the family using its defining arithmetic mode. [Surface rules](../../surface/spec/SPEC.md)
- VC-017 distinguishes the generated C typedefs and header guards of structurally different types, including signed and unsigned 32-bit fields of the same width. Provider `foo` taking `w` and `foo_i1` taking a word previously shared a guard that suppressed the second prototype. Regenerate native package headers and consumers together. A file-qualified `local` selection can specialize a private worker reached from an export. C++20 borrowed adapters accept ranges and writable byte spans. Configured assembly callbacks still require the first formal to be a register operand. [Type labels](../../core/Vive/Core/TypeLabel.lean) · [C++ calls](../../core/design/packages.md#pass-borrowed-ranges-from-c20)
- VC-014 names the mismatch-refusing guard `byte_require_equal(left,right)` in `std.byte_ranges`. Update calls that used its earlier name `byte_equal`. The Boolean query `byte_equal` belongs to `std.byte_order`. Both modules can now be imported together. [Byte range client](../../core/bench/byte-ranges/ranges.vive)
- VC-014 connects consuming B-tree iterators to their original residents at each read and release. The catalogue checks 58 original public declarations at concrete arguments, including borrowed queries, shared ranges, owned projections, release and reuse. The representation and key-order premises are stated per operation. [Ordered map contracts](../../core/spec/SPEC.md#ordered-maps-and-sets) · [Original clients](../../proofs/lean/checks/Ordered.lean)
- VC-009 and VC-015 compare the full set of permitted source service responses across both admission policies and schedules with the responses reached by finite executions of the parsed native service under independent pthread creation decisions. Required startup failure has process status 70. The theorem identifies the actual issued unit, backend and schedule profile. [Startup alternatives](../../proofs/lean/ViveProofs/Concurrency/Communication/Service/Outcomes/Startup.lean)
- VC-018 diagnoses a duplicate declaration at its second header. Body edits that end in a line comment preserve the next declaration on the same source line by inserting a separating newline. [Diagnostic cases](../../proofs/lean/checks/Diagnostics.lean) · [Edit fragments](../../proofs/lean/ViveProofs/Effects/Api/Edits/Fragment.lean)

## Draft 363 / contract 376 — grouped fields, typed calls and ordered ranges

- VC-001 and VC-004 let adjacent record or resource fields share a type. `x y:word` declares `x` and `y` in order. A braced declaration previously fused the two names in this spelling. Write `xy:word` if a single field is intended. Indented lines contain one or more complete typed groups. A leading `read` or `order` applies to the whole group. Within `x read paired y:word`, the four words name fields. A field named `derive` needs its own annotation. [Field reader](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Nominal/Fields.lean)
- VC-001 and VC-007 evaluate computed inputs next to `..` in a standalone logical call. A caller may write `add_to(.., increment(n)? +% 1, 0)?`. The enclosing `word(read_id(..)?)` converts a specialized fixed-width result after successful return. Either refusal preserves the destination. A word result directly follows the callee’s publication on each exit. [Call cases](../../core/tests/integration/source_forms/frame_places.py)
- VC-007 and VC-009 preserve each explicit operand in `parallel` and both partitions of `fork`. In `parallel inc with result | idle -> ...`, the first slot is literally named `with`. To supply `input` and `result`, write `parallel inc input result | idle -> ...`. A grant-only arm supplies zero slots. Write `work n @txn:left` to supply `n` alongside the marker. The current `parallel` gate derives the grant from the worker signature and can accept a misspelled grant marker. An arm with all operands omitted still infers its initial formals. In `fork inc idle with ...` the partition marker follows both target names. [Worker binding](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/StorageCall/Parallel/Binding.lean)
- VC-009 preserves instruction clocks in an entry whose reachable closure schedules workers. Specializing a call to `buffer.repeat` had inserted 14 additional jumps in its loan cleanup. Emitting the two original successors directly restores the step count. Reusable package worker bodies are independent of the other selected roots. [Specialization layout](../../core/Vive/Core/KeyLower/Concrete.lean)
- VC-012 and VC-018 bind an unqualified call to a file-private Surface body ahead of a public physical procedure with the same name. In a module where physical `h` returns 13 and private `h(input)` returns `input+1`, an unqualified `h(3)` previously returned 13. It now returns 4. Write `mixed.h(3)` to select the public procedure and return 13. Editor definitions follow the same binding. [Paired calls](../../surface/tests/component/test_package_signatures.py)
- VC-012 and VC-017 distinguish discovery of a path from admission of a Core import. The loader recognizes a `.vive` suffix or a slash as a path. A bare Core dependency must be a relative `.vive` path. A qualified import may name a file or module and introduces its written alias. The ordinary Core document reader derives the physical imports followed by declarations. [Import targets](../../proofs/lean/ViveProofs/CoreSyntax/Import/Targets.lean)
- VC-017 preserves the boundaries between specialization arguments, provider identities and each nested nominal descriptor in a native symbol. Moving an allocator from `Outer` to `Inner` in `Outer<Inner>` previously gave identical flattened metadata. Different type arities could also alias a provider suffix. Rebuild native packages and clients together if a generic instance uses a `vive_pkg_` nominal tag, an absent record, a literal origin starting with `!`, or a nominal with host or allocator metadata. The loader chooses a fresh `.import.vive` name for a generated numeric template if its default path belongs to a source file. [Symbol identity](../../proofs/lean/ViveProofs/Packages/Symbol/Identity.lean) · [Template origins](../../proofs/lean/ViveProofs/Inference/Package/Workers/Names.lean)
- VC-012 gives the exact wire values of qualified subset members and every selected cell of a family-typed unsigned column. `field:uN<F>` emits the table at the declared width, preserving each original row and source site. Its value is the tag assigned to that row’s member by the visible `F`. [Subset resolver](../../proofs/lean/ViveProofs/Codes/Subset.lean) · [Header and body passes](../../proofs/lean/ViveProofs/CodeColumns/Scope/Source.lean)
- VC-002 and VC-007 derive active typing certificates for local workers from a successful ordinary monomorphic Core check with inferred permissions, validated external headers and body inspections. The proof reconstructs the least fault policy at visited sites, protocol grants and positional call permissions. Table preservation considers the feasible exits of primitive instructions. [Admission proof](../../proofs/lean/ViveProofs/Typing/Producer/ActivePolicy.lean) · [Preservation](../../core/Vive/Core/Preservation.lean)
- S-EFFECT-001 preserves the complete returned public API and its fingerprint on changes of statement bodies or token positions in accepted provider-free ordinary graphs with the same lexical declarations, imports, visibility, schemas, headers and forwarding labels. This includes queries for concrete aliases. [Source edit theorem](../../proofs/lean/ViveProofs/Effects/Api/Edits/Changes/Query.lean)
- VC-014 certifies the shared double-ended B-tree range. Any sequence of front and back reads consumes each eligible rank at most once and exhausts the interval after its initial length in calls. The proof includes exact key cuts, both opening grants, recovery when the second is denied, and cloning the active paths. It assumes a valid balanced tree with stable ordered residents. [Range contract](../../core/spec/SPEC.md#ordered-maps-and-sets)

## Draft 362 / contract 375 — published edits, dispatch arguments and package identity

- VC-004 and VC-015 now diagnose a native export that could write to an ordinary logical record or array passed by value. For `holder.total = holder.total +% amount`, a Vive caller observed 10 after adding 3 to 7, while the C caller still held 7. Use `edit holder:Counter` and pass its address to publish the edit, or `val holder:Counter` for a local copy. The check follows helper calls and writes before refusal. Rebuild compiled dependencies that publish array effects. The logical parser also accepts stores through nested fields such as `holder.inner.total = value`. [ABI examples](../../core/tests/integration/objects/README.md)
- VC-007 preserves the explicit slot list of an indexed call. `dispatch tag in work with @txn:left -> done bad` supplies zero slots and one grant. A one-argument `work` previously read slot zero. Write `with tag @txn:left` to pass the tag. Argument names such as `with` and `else` retain their slots through frame expansion. The Core grammar also records `fault`, optional arguments of `tail` and the two required `fork` destinations. [Arm binding](../../proofs/lean/ViveProofs/CoreSyntax/Dispatch/Binding.lean)
- VC-007 and VC-017 distinguish native package symbols for different types with identical printed names. The old spelling `u8` could select the same symbol for a byte and an integer with the full byte domain. A literal nominal name could also match an application. Rebuild affected compiled packages and their clients together. The type component recovers the structural type, and accepted source with a checked key library yields distinct selected worker names. [Symbol identity](../../proofs/lean/ViveProofs/Packages/Retained/Symbols.lean)
- VC-012 accepts a qualified subset such as `tag in Event::[Read, Write]` and a family on an unsigned column such as `event:u8<Event>`. Every bare cell then resolves in that family and must fit the column width. Imported members use the same wire values in lookups, headers and iteration. [Column declarations](../../core/design/packages.md#attach-attributes-to-named-codes)
- VC-017 accepts `[[exports]]` groups with explicit procedure names, shared C prefixes, exact aliases and per-group placement. Each name and symbol occurs once. A group can request `local`, `inline` and `call_sites` along with the corresponding `[native]` lists. [Manifest example](../../core/design/packages.md#group-public-procedures)
- VC-014 adds `byte_equal` to test the lengths and contents of borrowed byte views, with ordinary refusal on a mismatch. `ascii_unsigned` scans a word in radices 2 through 36, including an optional sign and applicable binary or hexadecimal prefix. It consumes digits through overflow. With zero matching digits it returns the initial position and zero values. [Byte ranges](../../core/std/byte_ranges.vive) · [Integer readers](../../core/std/primitives.md)
- VC-012 accepts ordinary and explicit `invoke` calls with whitespace operands inside a named tuple loop. In `static for (member, value) in Action`, `invoke pair total value tmp ?` resolves the same operands as its parenthesized spelling. The parser checks for `in [` after the binder before treating the body as a literal table. [Header recognition](../../proofs/lean/ViveProofs/Parser/Layout/Calls/Header.lean)
- VC-015 relates the complete serial outcome set of every selected library worker to its interpreted source, including finite return, refusal, fault, blocking and divergence under partial or nondeterministic providers. The comparison with a named generic worker uses its instance relation. [Specialization](../../proofs/lean/ViveProofs/Libraries/Authored/Behavior.lean)
- VC-018 uses the checked manifest unit whose canonical path and contents match the active editor document. Opening the target of a symlink now resolves checked locals and qualified calls. Retargeting the link to a different file with identical text refreshes definitions to the new path. [Manifest regression](../../core/tests/integration/tooling/project_lsp.py)
- VC-014 follows each borrowed B-tree cursor from either endpoint or a key bound. For a valid balanced tree with a strictly ordered sparse store, the selected reader yields the original pairs in order, and every call after exhaustion refuses with the cursor intact. Opening a nonempty tree requests two words per level. Cloning copies the active path and preserves the original on either exit. [Cursor history](../../proofs/lean/ViveProofs/Libraries/BTree/Cursor/History.lean)
- VC-003 checks the emitted C walker for recursive cleanup against exact destructor receipts, including the saved parent link, member restoration and final release. Its termination argument assumes finite, independently owned typed storage and target support for recovering a containing object from its member address. [Native cleanup](../../proofs/lean/ViveProofs/ABI/Resources/Threaded/Public.lean)

## Draft 361 / contract 374 — typed ranges, named columns and ordered queries

- VC-004 opens a typed subrange with `view.open`. A typed parent measures both start and length in elements of its own type. A byte parent measures the start in bytes. `slice.open` can open a subrange of a typed slice. In a Surface procedure a fresh local inherits the parent’s type and access. A declared read-only child can borrow from a mutable parent. [Typed ranges](../../core/tests/integration/object_views/README.md)
- VC-007 expands `%Frame` within the actual arguments of a call. Using a frame marker for a callee or continuation previously could resolve a field name as a procedure or label. Write that procedure or label directly. The operand boundaries also cover fork, dispatch and parallel calls. [Call cuts](../../proofs/lean/ViveProofs/CoreSyntax/Layouts/Cuts.lean)
- VC-003 preserves working names, loan parents and public exit masks when a reified declaration binds private inputs or stages results. Two earlier malformed programs could redirect a loan or merge public formals under one generated name. A producer of staged declarations must keep working slots distinct and retain the exact published positions. Ordinary source admission constructs the private bindings itself. [Binding names](../../core/Vive/Core/Check/Declared/BindingNames.lean)
- S0 allows a static loop to bind a named code member and every attribute in declaration order. The tuple arity includes the member, and each parameter name is distinct. Floating attributes bind their IEEE bit words. For a call in the body, use `invoke pair(total, value, temp)?`. The prepass in this edition can read the whitespace form as part of a literal table and diagnose a missing `(`. The source grammar also describes nested type and ambient declarations in a family and `name := expression` in a logical body. [Column bindings](../../core/design/packages.md#attach-attributes-to-named-codes)
- C0 gives typed storage instructions explicit source forms, including their operand roles, call windows, continuation targets, embedded Surface blocks and typed control. The combined reader derives the original program with the corresponding S0 or C0 production at each interval. [Composed grammar](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Reference.lean)
- VC-009 can certify 18 preprocessing profiles for an issued service. Each profile has a scheduler at label boundaries and another that may switch between effects in a label. The reported guarantees distinguish the two selectors. A complete worker certificate covers observed reports and ordinary process status, under the stated LP64 runtime, launch and storage assumptions. [Service targets](../../core/Vive/Compiler/Service/Worker/Targets.lean)
- VC-016 permits native coalescing of a fresh result with a short-lived aggregate, bulk copies and repeated fills under the analyzed ranges and layouts. For a certified terminal view copy the proof follows the actual emitted worker and public return. Ordinary fresh payload allocation can opt into stronger alignment when the size is a multiple of the requested alignment. [Terminal view copy](../../proofs/lean/ViveProofs/Renderer/Objects/Bulk/Public.lean) · [Allocator](../../core/tests/integration/allocators/README.md#align-a-fresh-payload)
- The selected word-key planner merges two maximal runs into one index array, or uses stable byte passes with a histogram when there are further runs. The proof accounts for the single allocation and every refusal, including overflow. It covers the public forwarding spelling and the settlement variant. [Cached sorting](../../proofs/lean/ViveProofs/Libraries/Resident/Cached.lean)
- For a map or set satisfying the balanced degree-five representation, the selected Reference workers return the exact original resident for lookup, first, last and inclusive or exclusive bounds in either direction. An absent resident refuses with a vacant result. The tree and memory are preserved. [B-tree queries](../../proofs/lean/ViveProofs/Libraries/BTree.lean)
- `renderedDestruction` lists the type, C symbol and declaration location of each named destructor in the issued unit. Its proof follows nested owners, dynamic buffers, compaction cursors and sparse stores under the represented payload and parsed LP64 runtime headers. The receipt records each live owner released and accounts for the final capacity. [Destructor reader](../../proofs/lean/ViveProofs/ABI/Resources/Public.lean)
- Editor lookups now identify the authored binding at the cursor when a synthetic formal shares its coordinates. An imported frame argument could otherwise take precedence over a local variable, and a generated receiver could hide a getter name. [Binding lookup](../../proofs/lean/ViveProofs/Diagnostics/Editor/Navigation/Locals.lean)

## Draft 360 / contract 373 — direct calls, scheduler outcomes and cached keys

- VC-007 resolves `name.extent` against the receiver in every direct call. Previously a restricted call read a layout extent of `8` for a local record field containing `99`. Isolated and tail calls had the same ambiguity. Core now rejects the collision and accepts the field when its layout has a distinct name. Rename one receiver or read the field explicitly. A staged `input => result` also counts as one callee position during inference, so the next bare slot acquires its own formal type. [Direct operands](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Bytes/Calls.lean)
- VC-003 preserves the declared type of an SSA read when several slots have the same absent value. A `slots.mask` on the suppressed refusal edge of a quiet call previously read the word home for both its sparse store and its index. From successful admission and the retained worker lookup, the producer derives operand types for every reached allocated instruction. [Producer](../../proofs/lean/ViveProofs/Typing/Producer/Operands.lean)
- VC-015 reserves the requested public symbol before assigning protected helper names. A generated default export used to duplicate `surface_export` when a retained helper had that name. The helper now receives a fresh symbol. Every successful export preserves the requested name and emits distinct procedure names. [Name assignment](../../core/Vive/Surface/Export/Symbols.lean)
- The Surface grammar describes `invoke f(input, =>, result) ?` and the other explicit policies. It also includes indented dynamic interfaces with open host tables or closed alternatives. [Interface reader](../../proofs/lean/ViveProofs/Parser/Frames/Indented.lean)
- VC-009 follows the same launch options and denial across different scheduling orders. Each run issues its own private grant identities. The observed C service proof compares the resulting decoded report and process status against the stock Reference result. An `all-orders` certificate gives agreement on every finite return and proves permanent nonreturn for a stranded launch. Recurrent selectors reach a terminal or quiescent state. [Schedule theorem](../../core/Vive/Compiler/Service/Worker/Orders.lean)
- VC-002 relates divergence of the interpreted lexical worker and its selected Reference instructions under the same provider, including nondeterministic replies. VC-007 follows package grants from captured declarations through preparation to the published header and transitive effects. [Divergence](../../proofs/lean/ViveProofs/Expressions/Resources/Divergence.lean) · [Grants](../../proofs/lean/ViveProofs/Effects/Package/Grants/Pipeline.lean)
- VC-005 follows initialized owner transfers across the parsed C worker group, including suspended callers, private results, receipt order and the public wrapper. VC-019 bounds retained-frame discovery attempts and peak pending declarations by the input catalogue size. [Managed calls](../../proofs/lean/ViveProofs/ABI/Mapped/Owners/Groups/Execution.lean) · [Retained frames](../../proofs/lean/ViveProofs/Cost/Inlining/Product.lean)
- The generic cached-key worker proves stable ordering by the actual projected keys. Settlement consumes each acquired key in reverse order, including after a refusal. Failed planning or settlement preserves the original resident window. [Cached-key contract](../../proofs/lean/ViveProofs/Libraries/Resident/Cached.lean)
- C0 describes map name interpolation, reverse lookup, word and byte captures and layout sets. The reader derives each accepted header and the associated workers from the maintained grammar. [Map declarations](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Maps/Linked.lean)
- For a checked `compact_finish` worker, the selected Reference and parsed C models move the same suffix even when it overlaps the destination. They preserve backing identity, capacity and all other cells. The complete worker takes two blocks for an adjacent or exhausted suffix and `2*n+4` blocks for `n` moved elements. [Compaction](../../proofs/lean/ViveProofs/Renderer/Compaction/Finish/Correspondence.lean)

## Draft 359 / contract 372 — call permissions, logical bodies and stable sorting

- VC-007 corrects named permit positions after forwarded scalar results. In `call.permit[read@gate] adjust x => result gate spare bad ?`, the reader counted `=> result` as extra inputs and granted a read of `bad`. It now treats `x => result` as one input. Both `read@gate` and `read@1` reject a provider that reads only `bad`. Grant `read@bad` or `read@3` when that read is intended. [Position proof](../../proofs/lean/ViveProofs/CoreSyntax/Call/Forwarding.lean)
- VC-007 checks each prepared call against the actual selected implementation in its declaring module. A local generic `policy<T>` could forward a branded `State.val` to an imported scalar implementation that lacked permission to use the brand. The original brand owner now governs admission. Use an implementation with the declared authority. The proof recovers argument counts, slot bounds, types, window coordinates and separation from successful admission. [Prepared calls](../../proofs/lean/ViveProofs/Typing/Producer/Calls.lean)
- C0 defines `PERMIT-SEGMENT` for an effect or field component. The root is an operand name or decimal index. Rendering a parsed permission with canonical indices and parsing it again preserves the policy. Materialized workers in modules with other registered methods also receive policy verdicts from their own selected closure. [Permission grammar](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Permit.lean) · [Policy verdicts](../../proofs/lean/ViveProofs/Diagnostics/Policies.lean)
- S-FRAME-002 rejects a visible statement after an inline body. Previously `fn probe() -> out:word = 0` followed by an indented `out = 1` silently discarded the assignment. Use an indented body for a sequence of statements. Trivia following an inline expression is accepted. Standalone slash comments also work between logical declarations and before the first one. [Reader](../../core/Vive/Surface/Frame/Logical.lean)
- VC-012 gives private procedure identities four components, including the source file. A private `id` in `app@1`, module `relay`, file `worker.vive` previously collided with public `id` in package `app@1/relay`, module `worker.vive`. The new encoding preserves the intended two calls. Source and object archives with earlier private keys passed the compatibility cases. Imported types named `vacant` also preserve the meaning of explicit slot vacancy in a procedure’s exits. [Private names](../../proofs/lean/ViveProofs/Effects/Package/Names.lean) · [Vacant results](../../proofs/lean/ViveProofs/CoreSyntax/Linked/Vacancy.lean)
- C0 expands literal table offsets only for public and private declarations. Previously `policy table data u8 offsets ends u8` lost its qualifier and emitted two public workers. Use a plain header or `private table`. An offset companion starts at zero and records each cumulative decoded row length. [Offset contents](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Tables/Offsets/Contents.lean)
- Surface editor calls can supply remaining inputs and results with `..` after the explicit handler, container and index. This includes a generic handler whose result type is inferred from the resident. [Example](../../core/tests/integration/objects/README.md)
- VC-013 preserves an unmasked pending x87 exception and its sticky flags across a callback’s change of control words. The reader checks the runtime’s no-wait control sequence. [Lifecycle and native probes](../../core/design/ieee/README.md)
- VC-019 gives a sharp upper bound of 17,915 expanded rows for the checked inline policy, given ordinary local names and ordered entry-check intervals in the prepared index. The witness exercises the bound with real source calls. The emitter walks the expanded rows in tail position. [Bound](../../proofs/lean/ViveProofs/Cost/Inlining/Rebuild.lean) · [Attaining program](../../proofs/lean/checks/Inlining.lean)
- The selected `slice_sort` now has a terminating stable-permutation theorem for every allocation policy. A supplied `slice_sort_by` comparator may refuse. Both exits preserve the complete residents and the order of ties. The proof accounts for scratch requests, allocations, disposal and the original held capacity, including fallback after either denied request. [Public contracts](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/Contract.lean)
- Inside a literal family table, line breaks following `[` or preceding `]` determine header boundaries. Internal breaks between items, within tuples and around their punctuation are whitespace. Margin declarations open a continued table with `[` at the end of the first line. Indented bodies also allow a cell to share the opening or closing line. The Lean and Python readers use the source token positions. [Layout](../../proofs/lean/ViveProofs/Grammar/Layout/Reader.lean)
- The three public vector key operations now have Reference contracts. The direction query distinguishes nondecreasing keys, strict descent and mixed runs. The permutation query returns the exact stable index order on a successful scratch request. `vector_stable_sort_by_key` preserves the vector and memory when the input is sorted, and preserves every original pair on allocation refusal. Applying its plan takes at most 3 + 13n instructions. [Vector contracts](../../proofs/lean/ViveProofs/Libraries/Resident/KeySort.lean)
- The service worker proof reports which native selectors it covers. `any-selector` gives the same observation at the checked budget for every selector. `all-orders` also proves eventual return or quiescence under recurrent selection and gives a turn bound for prompt selection. The reader covers portable C, little-endian LP64 helpers and successful pthread starts. [Schedule theorem](../../core/Vive/Compiler/Service/Worker/Orders.lean)
- VC-013 requires an ordinary product for a C record layout, including configured declarations. A configuration that added a variant tag to a C record previously issued a product read without its tag. It now receives the ordinary-product diagnostic. Use a product for the C representation. The descriptor judgment is equivalent to successful layout construction for every declaration table. [Object layout](../../core/Vive/Core/Reference/ObjectCodec/Declarations.lean)

## Draft 358 / contract 371 — native service identity, imported types and stable permutations

- VC-008 and VC-015 distinguish witnessed static policy failures with the `refuted` verdict. Consumers of `workerSafety` and `isolation` should handle `refuted` alongside `unsupported`, which denotes an unresolved query. `firstUnsupported` retains its six terminal fields and gains `model`, `policy` and an ordered `path` of feasible call sites or callbacks. `refuted_iff` proves the verdict exactly for a checked query under this static model. [Policy diagnostics](../../proofs/lean/ViveProofs/Diagnostics/Policies.lean)
- VC-013 changes the ABI of explicitly edited scalar or object inputs in direct C providers. Add `noescape`, accept writable pointers, and rebuild the provider and package archive against the regenerated header. For an ordinary by-value input, remove `edit`. Both exits retain the edited values. [Migration](../../core/tests/integration/object_providers/README.md)
- VC-004 allows shared calls on mutable typed views and byte projections of unrestricted, padding-free object fields. `edit.call` accepts fixed array cells and exclusive array fields with copyable, forgettable elements. The index is checked before the handler runs. `buffer.repeat` initializes a fresh buffer from a copyable seed. [Views](../../core/tests/integration/object_views/README.md) · [Fixed cells](../../core/tests/integration/objects/packets.vive) · [Buffer initialization](../../core/std/owned-vector.md)
- Host exports can retain several exclusive `slots<T>` handles in declaration order. A worker fault disables all handles in the call until disposal. The `[native].call_sites` setting supplies C++17 objects that reuse checked range bounds. `[native].separate` preserves external calls to selected sources across generated C units. Inline headers retain their own indexed edit facts. [Package settings and examples](../../core/design/packages.md) · [Both emitted entries](../../proofs/lean/ViveProofs/Protocols/Native/Package.lean)
- VC-009 and VC-015 preserve private service bank identities across calls, forks and moves. A skipped unbanked activation could shift a denial onto another worker. Moving an owned result could leave its bank behind. Service emission counts the reached activations and transfers the complete bank. The original native launch replay recovered all 32 previously differing outcomes, including five incorrect success statuses. [Bank emission](../../core/Vive/Compiler/Service/Banks/Emission.lean)
- `serviceWrapper` locates the C entry point of the actual issued unit, checks both `VIVE_OBSERVE` profiles and verifies the worker call, slot masks, receipts and exit status. Its report theorem requires the called C worker to supply the matching public state. `serviceExecution` supplies the corresponding comparison across Reference graphs. [Wrapper](../../core/Vive/Compiler/Service/Wrapper/Verify.lean)
- VC-012 records the defining origin of every reachable nominal in an exported signature, including through forwarding and archive publication. A consumer’s `source.N` previously displaced a dependency’s `source.N` with the same spelling and bounds. The call now requires the dependency’s type. A forwarded builtin `Bytes` or `Words` also retains its original view type when a consumer shadows that name. [Published bindings](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Bindings.lean) · [Builtin view](../../proofs/lean/ViveProofs/Effects/Package/Types/Builtin.lean)
- VC-007 establishes callable interfaces during configured admission. Retained callbacks must resolve with the declared arity, read-only inputs must be live and body shape must agree with the leaf kind. A configured callback with an extra type argument now diagnoses the mismatch at its declaration. [Checked interfaces](../../proofs/lean/ViveProofs/Typing/Producer/Headers.lean)
- C0 names the four assembly productions and their lexical constituents. The independent reader checks line boundaries and clauses of each complete block. S0 factors the shared declaration-family `static-header` so its token derivation can be checked at the boundary of a physical frame body. [Assembly reader](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Assembly/Reference.lean)
- The stable slice helpers now have terminating Reference proofs for natural run detection, bottom-up index merging and applying a permutation. Equal keys keep their original order. Applying a plan takes at most 4 + 19n instructions, including each exchange worker. Scratch preparation needs two arrays of sufficient length and an exact read-only three-way comparator. [Run scan](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/RunEnd/Worker.lean) · [Merge plan](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/IndexPlan/Worker.lean) · [Application](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/Apply/Contract.lean)
- VC-013 relates issued C owner operations with staged word outputs to the prepared Reference operation. This includes a dynamic read following scoped initialization. A checked frame gives exact release accounting. [Linked result](../../proofs/lean/ViveProofs/ABI/Mapped/Owners/Words/Linked.lean) · [Release receipts](../../proofs/lean/ViveProofs/ABI/Mapped/Owners/Words/Receipts.lean)
- C0 spells out all 24 ordinary system operations and their operand forms. Word operands allow bounded decimal and hexadecimal literals. Bank operands use bounded decimal literals. The proof connects the grammar to instruction resolution in the current scope. [System productions](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/SystemRules.lean)
- An S0 logical unit can interleave complete C0 declarations with its Surface declarations. The composition reader checks their original line intervals and gives a derivation in the extended grammar. Its preparation theorem also binds the result after frame expansion to the loader’s output. [Composed grammar](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Reference.lean)
- The allocation-free fallback also terminates on a nonempty slice with an exact read-only comparator. Its recursive cuts use lower and upper bounds, so every rotation moves residents across strictly unequal keys. The order of ties survives a later comparator refusal. A successful return gives a sorted permutation. [In-place merge](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/Splice/Worker.lean) · [Fallback](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/InPlace/Worker.lean)
- Package transfer connects two source manifests through the issued logical header. Given matching provider documents for the saved qualifier and origin bindings, consumer preparation derives the same symbol, parameter types, labels, modes, result and grants for every public callable. [Transfer](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Documents.lean)
- `serviceWorker` joins the retained source interpretation to the parsed emitted C worker and its reporting entry. It proves the decoded result and exit status at every completed launch, assuming the modeled C helpers, successful launch preflight and pthread creation, and the stock turn order. Pending launches are observed at the prescribed budgets. [Worker proof](../../core/Vive/Compiler/Service/Worker/Invocation.lean)

## Draft 357 / contract 370 — paired signatures, service launches and slice search

- S-MODULE-023 checks shared prototypes in either declaration order. With `first` and `last` swapped in the implementation, a repeated prototype after the body previously made `return last` return 5 for arguments 3 and 5. It now returns 3. Paired package preparation also checks the physical signature against its resolved logical contract. Align mismatched nominal types, access modes or explicit origins with the public declaration. [Prototypes](../../proofs/lean/ViveProofs/Effects/Package/Prototypes.lean) · [Contract](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Contract.lean)
- C0 resolves every `%` group in an ordinary or foreign signature, including in a file with zero frame schemas. Previously `%Missing` could disappear from the arguments. Load the defining frame with its consumer or declare the slots explicitly. The procedure and foreign productions describe typed signatures, C and vtable targets, callback `via` and provider effects. [Groups](../../proofs/lean/ViveProofs/CoreSyntax/Frame/Groups/References.lean) · [Foreign declarations](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Provider/Reference.lean)
- VC-003 checks distinct variant tags and total payload arity on configured declarations. A duplicated `Keep` tag or a two-slot claim for one actual field previously reached `inject reply Keep x`. Supply unique tags and the actual field counts. [Configured declarations](../../core/Vive/Core/Check/Nominals.lean)
- VC-005 retains the coordinate slots that identify a child loan when SSA opens a method-bound slice. Replacing those private coordinates with equal public values could prevent an edit of a disjoint sibling. The original child identity is preserved through `SSA.build_children`. [Producer](../../core/Vive/Core/SSA/Build.lean) · [Sibling edit](../../core/tests/unit/CoreTyping.lean)
- S-LEX-001’s whitespace rule applies to declaration prepasses, including `codes … lookup`, private procedures, imports and namespace markers. Tabs and repeated spaces now select the intended reader. The family lookup proof identifies the exact byte labels and standard rows in a generated lookup. [Lookup](../../proofs/lean/ViveProofs/Parser/Family/Lookup/Checked.lean)
- VC-015 adds `serviceExecution` for service entry. Its proof covers every configuration of the stock Reference scheduler on the linked and prepared graphs, including exact reports and denials. `serviceInput` identifies whether the comparison extends to the retained source interpretation. The C product theorem identifies the issued lowering. [Service products](../../core/Vive/Compiler/Service/Product.lean)
- The native emitter folds the ordinary refusal edge of a sealed worker after window preflight. The selector is correct under the worker’s exit promise. A fault after a write still runs cleanup. The mapped owner-loop proof also relates the actual linked host packet to its Reference operation under each supported preprocessor profile and the configured allocator. [Sealed call](../../core/Vive/Core/Native/Transfers/Check.lean) · [Host owners](../../proofs/lean/ViveProofs/ABI/Mapped/Owners/Link.lean)
- The selected Reference contracts cover all 20 public operations in `slice`, `slice_match` and `slice_search`. They give exact descriptors, membership, matching, sortedness, lower and upper bounds, and first-match search. Sorted inputs establish the search partition. Resident rank selection and unstable sorting also admit the checked directional comparator with a runtime field choosing the order. [Shared slices](../../proofs/lean/ViveProofs/Libraries/Slices.lean) · [Directional comparator](../../proofs/lean/ViveProofs/Libraries/Resident/Directional.lean)
- C0 expands grouped signatures for private assembly blocks. For `in %Bytes.input ok %Bytes err %Bytes.input`, the declared input survives both exits and the fresh result becomes live on success. Use `in -` for an intentionally empty signature. `call.isolated` and `call.permit[…]` use the same argument groups and callee type constraints as ordinary calls. [Group binding](../../proofs/lean/ViveProofs/CoreSyntax/Layouts/Binding.lean) · [Assembly fixture](../../core/tests/integration/native_assembly/main.vive)
- VC-012 retains the defining module when forwarding a nominal. If conventional package qualification would select a different module, the logical header uses the exact origin, such as `owner@1/a.N` for `N` in module `a` of package `owner@1`. [Binding](../../proofs/lean/ViveProofs/Effects/Package/Types/Binding.lean)
- VC-001 and VC-013 use unsigned word literals for owner allocations and narrow their offsets to `size_t` at checked accesses. The export requesting 2⁶⁴−1 words now compiles and refuses allocation on both 32- and 64-bit targets. Previously the unreachable accesses could trigger C diagnostics at compilation. [Owner fixture](../../core/tests/integration/initialization/owners.vive)

## Draft 356 / contract 369 — callable grants, nominal headers and resident ordering

- VC-015 checks default callable protocol access against the retained worker table. With `result = 7` and `channel.peer-closed` only on the false edge of `result == 7`, the Reference host and native export now both return 7. If a runtime input controls that edge, both reject the call before execution. The Reference host executes the original graph with the requested policy and fuel. `samePreflight` includes exact denials. [Preflight proof](../../core/Vive/Compiler/Optimization/Lowering.lean) · [Pipeline](../../proofs/lean/ViveProofs/Optimization/Pipeline.lean)
- C0’s `storage-nominal` production covers records, resources, ordinary and sealed variants, borrowed hosts, opaque owners and callback tables. For successfully loaded physical modules, every checked nominal declaration derives from an original header with its field, arm, origin and derived operation groups. The reader proves the counts agree. [Header grammar](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Nominal/Reference.lean)
- C-LEX-001 spells out all 16 stock channel, publication and transaction instructions. Four channel instructions take a named slot, `publication.publish` takes a natural number, and the other 11 take zero operands. The proof connects the production to actual instruction resolution in scope. Imported type names now retain their meaning in value slots while `@txn:fresh` and `@pub:root` keep their protocol states. Previously imports named `fresh` or `root` could rewrite these states. [Instructions](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Library.lean) · [Markers](../../proofs/lean/ViveProofs/CoreSyntax/Protocol/Nominal.lean)
- VC-012 resolves an explicit package import alias before a qualification matching the enclosing module. In `module relay` with `import lib as relay`, the forward `relay.id()` selects the public member of `lib`. The unqualified `id` names the local member. This now agrees across logical checking and physical emission, including the member’s result and advertised grant. Use the unqualified name for the local member. [Qualifier proof](../../proofs/lean/ViveProofs/Effects/Package/Qualifiers.lean)
- S-EFFECT-001 keeps the bound on a shared header implemented by a private forward such as `leaf = q.id()`. Each caller supplies the advertised grant even for a pure target. A pure header rejects a target advertising spawn. Further ordinary aliases inherit the first advertised bound on the path. A caller that invokes a spawn-grant alias must itself declare `!{spawn}`. [Forwarding authority](../../proofs/lean/ViveProofs/Effects/Forward/Authority.lean)
- VC-007 and VC-015 preserve the names of public arguments, staged results and exits during specialization. A positional instruction still names its body-visible copy. Previously a generic call could leave a generated destination name in a public success contract. The rebuilt `root` in the regression retains `answer`. [Staged result](../../core/tests/unit/CoreTyping.lean)
- `slice_select_nth_unstable` has a terminating Reference contract for every rank in a valid typed resident window. Success is equivalent to an in-range rank, with every earlier key at most the selected key and every later key at least that key. An invalid rank refuses with the original buffer. The proof covers the recursive group-median fallback. Supplied comparison can refuse after exchanges that preserve every resident and its owned fields. [Selection](../../proofs/lean/ViveProofs/Libraries/Resident/Select/Contract.lean)
- The natural `slice_sort_unstable` worker now has a checked sorted-permutation theorem too. The proof includes the sampled reversal, limited insertion, recursive partition and heap fallback. The two worker proofs preserve capacity, exterior and memory. Their ordering uses the declared fields, and requires word-sized lengths only for owners whose contents enter comparison. [In-place sort](../../proofs/lean/ViveProofs/Libraries/Resident/Sort/Contract.lean)
- VC-012 binds a named forward by the public header’s position even when the implementation renames its formals. Given `leaf(first:N,last:N)` implemented as `leaf(last,first) { return last; }`, calling `q.leaf(first:3)` with 5 for the remaining argument previously returned 5. The physical call now returns 3 and keeps the declared origin at that position. [Positional correspondence](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Forwarding.lean) · [Regression](../../surface/tests/component/test_package_signatures.py)
- VC-004 follows the authored window coordinates of a framed call in evaluation order, including snapshots reused after intervening edits. For a named parent or an issued descriptor from dense octets, the proof gives exact window bounds, the unchanged caller on preflight refusal and the restored parent on either return. [Framed windows](../../core/Vive/Compiler/Correspondence/Framed/Windows.lean)
- VC-015 rechecks a specialized procedure with its established physical slice parameters and preserves the associated method bindings. Re-expanding a mutable child during recheck could move a later product to a different slot and leave its field operands pointing into the child. The corrected concrete reader preserves the original parameter homes and checks the rebuilt signature. [Child parameters](../../core/Vive/Core/Check/ChildParameters.lean) · [Binding preservation](../../core/Vive/Core/KeyLower/Defaults.lean)
- VC-013 checks both emitted preprocessor profiles for a public host record loop. The reader starts at the prepared host request and issued C, with a linked header and initialized physical inputs. It follows the loop test, body, update and any early exit. `sum_pairs` and the DefraDB `ordering_host` have direct comparisons under both profiles. [Host profiles](../../proofs/lean/ViveProofs/ABI/Mapped/Host/Profile.lean)

## Draft 355 / contract 368 — diagnostic paths, stored fields and template headers

- VC-018 resolves an editor diagnostic against the longest known document name followed by a valid source address. An open document supplies its own URI, text and version. Previously a colon followed by digits in `named:7: α.vive` redirected the error to line 7 of `named`. The LSP regression checks line 2 of the original file at version 37. [Address selection](../../proofs/lean/ViveProofs/Diagnostics/Editor/Choice.lean) · [Client](../../core/tests/integration/tooling/lsp.py)
- VC-004 reads a declared `len` or `capacity` as a field at any depth, including after movement of a disjoint sibling. Previously the nested selection tried to borrow the entire parent, which required the moved value. `b.left.len +% b.left.capacity` now returns 15 for the fields 13 and 2 after `move b.left.spare`. The proof traces a field value from its argument site to the callee even if a later argument changes the field. [Call inputs](../../core/Vive/Compiler/Correspondence/Framed/CallInputs.lean) · [Regression](../../core/tests/integration/source_forms/frame_places.py)
- S0 now derives parameterless `family Probe()` and `instantiate Probe()` and an interpolated `expand Write_{op}({group}::{member})` in a template. Use ordinary identifiers for family and fragment names and parameters, e.g. `Take` for a name formerly spelled `take`. The proof traces each successful header and use through its entire original token sequence. [Named forms](../../proofs/lean/ViveProofs/Parser/Family/Grammar/Declared.lean)
- VC-015 checks an optimized word comparison even when its predicted result depends on an earlier loop exit. Each incoming state obeys one of the proven interval conditions. The checker covers the original transfer of every such state. [Intervals](../../core/Vive/Compiler/Optimization/Intervals/Partition.lean) · [C decisions](../../proofs/lean/ViveProofs/Renderer/Words/Decisions.lean)
- VC-008 expands a scheduled inlined access into its original checked call, primitive and return. Repeating the selected tick at that leaf preserves the public slots, held capabilities and final world. The result applies to a completed prepared schedule and the expanded source schedule. [Scheduler proof](../../core/Vive/Compiler/Optimization/Scheduled.lean)
- The C view reader groups a complete target-cloned function including the `static inline` after its `#endif`. This restores the `renderedViews` verdicts for `qoi_header` and `qoi_info` in the frozen QOI client. [Worker reader](../../core/Vive/C/Views/Worker/Dispatch.lean)
- C0 typed storage includes `method` declarations and `bind` directives in the maintained grammar. Headers share the signature groups ending at standalone `ok` and `err`, with optional `private`, `cold` and `deadlock_free` in that order. A binding names its method, concrete or open type arguments and implementation. The proof relates canonical headers to production recognition. [Method grammar](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/MethodRules.lean)
- The C0 production `storage-type` includes the existing compact `slice.Name` form. `source_type` and `typed_slot` cover every accepted compact type spelling, including a nested dotted slice. [Slot derivations](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Slots.lean)

## Draft 354 / contract 367 — mutable positions, library operations and package identity

- VC-005 applies the mutable position rule to variant injection. Two injections previously could retain the same `mutbytes` descriptor simultaneously. Consume the earlier position, transfer it into a payload, or use a different descriptor. Paired roles are limited to ordinary records in supplied programs as well as in text. [Constructor rule](../../core/Vive/Core/Check/Flow/Products/Variants.lean)
- The Surface library reader verifies the complete parsed public declaration list of `surface/std` and the functional contracts of its 118 operations in 11 modules. It selects the documented provider for each module. The contracts describe their exact outcomes and state changes under the corresponding representation and allocator assumptions. UTF-8 validation gives the longest valid prefix and first error on an empty or backed view of representable length. [Operations and assumptions](../../proofs/lean/ViveProofs/Libraries.lean) · [Captured inventory](../../proofs/lean/ViveProofs/Libraries/Standard.lean)
- VC-007 relates the six structural key instructions to their declared mathematical effects, including self-comparison, aliased word operands and the scratch snapshot for hashing in place. A reached source location and its selected counterpart take finite ordinary paths to corresponding continuations with the exact visible frame. [Instruction model](../../proofs/lean/ViveProofs/Libraries/StructuralKeys/Sites/Model.lean)
- VC-012 canonicalizes published provider grants as sorted, distinct names. Archives from either declaration order of a dependency diamond merge when the grants agree as sets. Rebased calls follow their resolved worker at each site, including a private helper with the same name as a public root. [Grant sets](../../proofs/lean/ViveProofs/Packages/Grants.lean) · [Rebase proof](../../proofs/lean/ViveProofs/Packages/Rebase.lean)
- S-MODULE-023 preserves the exact names of local modules when generated qualifiers collide. In package `owner` with modules `owner.a` and `a`, `import owner.a` selects the authored `owner.a` in either order. When the intended target is `a`, import its exact name. [Scope proof](../../proofs/lean/ViveProofs/Effects/Package/Scope.lean)
- VC-013 diagnoses an unfinished `%[out` in a native assembly template during Vive admission. Previously the scanner counted it as an output reference and Clang rejected the generated file. Close `]` on that line or spell a literal percent as `%%`. [Output theorem](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Assembly/Checked.lean)
- VC-018 locates missing targets of `edit.call`, `ranges.call`, nested `split.call` and bindings at the requesting line. Rejected body operations report their own site once. [Selection diagnostics](../../proofs/lean/ViveProofs/Diagnostics/SliceIssues/Origin.lean)
- S-LEX-001 and S-FRAME-003 mask block comments before template expansion. A `]` or apparent import inside a multiline comment belongs to the comment. The proof preserves scalar columns and line breaks. [Comment intervals](../../proofs/lean/ViveProofs/CoreSyntax/Comments/Region.lean)
- VC-016 identifies the scheduler options covered by `selectedExecution` when optimization switches a worker from scheduled to serial execution. The `default` case uses the default allocation policy and fresh bank epoch. `arbitrary` quantifies over common options. `opt inspect --through guards` now describes a folded comparison of equal operands using the emitter’s own decision. [Schedule options](../../core/Vive/Compiler/Optimization/Selected/Bridge.lean) · [Optimizer client](../../core/tests/integration/optimizer_tools.py)
- VC-013 and VC-016 relate emitted C workers for flat word records and resources to their source effects through synchronous word providers. The proof includes ordered member transfers and result staging, with initialized inputs and a host implementing the same service under its declared ABI. [Provider composition](../../proofs/lean/ViveProofs/ABI/Aggregates/Providers.lean)
- VC-007 and VC-012 check the declarations of locals created while resolving a body, including opened sibling fields and matched call results. An open interface descriptor requires a borrowed receiver even when its slot is generated. Duplicate generated names now receive the ordinary duplicate-slot diagnostic. [Signature proof](../../core/Vive/Core/Check/Declared/Signature.lean)
- S-INFER-001 retains the expected type when a field or a propagated result uses a receiver whose type is still being inferred. That type can resolve a later call and supply the receiver’s declaration. Previously the order of arithmetic operands could decide admission. [Inference examples](../../core/tests/unit/SurfaceInference.lean)
- S-FRAME-003 uses the first content row to determine the indentation of a declaration template. Left-margin line comments between members can precede further indented declarations. The reader preserves their source rows. [Header and body proof](../../proofs/lean/ViveProofs/Parser/Family/Block/Read.lean)

## Draft 353 / contract 366 — frame states, shared grants and structural keys

- VC-004, VC-005 and S-FRAME-001 establish a field loan at its written argument. From `b.x = 5`, `inspect(&b.x, bump(edit b)?)?` used to increment the field before taking its address, then return 6. Admission now rejects the edit while the reference is live. A disjoint sibling edit remains legal. Perform the edit before the call if the intended observation is the updated field. [Reproducer](../../core/tests/integration/source_forms/frame_places.py)
- VC-007 and VC-015 require a name and at least one field in a frame header. A state clause naming a `vacant` field used to emit a vacant slot even though the clause required it live. Two different clauses could then lower to the same mask. Declare a `word` or `owner` field if a state holds it live, or leave it out of the clause. A bare `frame` keyword now diagnoses its missing name. [Physical mask proof](../../proofs/lean/ViveProofs/CoreSyntax/Frame/Mask.lean) · [Reproducers](../../core/bench/collections/frames.py)
- VC-018 reports the authored name in a Reference fault, including import-qualified and specialized procedures. The `propagate.vive` client at line 10 now reports `acquire` where it previously printed `__vive_proc_2`. Tools matching the message should use the source name. Generators supply their assigned declaration name for an anonymous procedure. [Source name theorem](../../proofs/lean/ViveProofs/Diagnostics/Specialization/Restored.lean) · [Client](../../core/tests/integration/source_forms/propagate.vive)
- S-EFFECT-001 applies a shared package declaration’s grant to calls through both `implements` and a same-name ordinary definition. For a published `!{spawn}` contract and a pure implementation, declare the grant on public callers or narrow the published contract. An explicit `!{}` on the body is checked independently. An implementation needing spawn requires the shared declaration to grant it. [Linked bounds](../../proofs/lean/ViveProofs/Effects/Package/Implementation/Link.lean)
- S-FRAME-001 and S-EXPR-001 limit a logical compound assignment to one name and a numeric operation. The formal grammar now rejects field, indexed and Boolean compound assignments, matching compilation. Use explicit assignments such as `xs[i] = xs[i] + 1`. The grammar describes typed local initializers and checked indexed stores directly. A static whitespace call such as `invoke {op} {value} out ?` now keeps its interpolated target and operands through substitution. [Grammar](../../surface/spec/grammar.ebnf) · [Update proof](../../proofs/lean/ViveProofs/Parser/Layout/Emission/Update.lean)
- VC-012 and VC-013 validate the source binding of each selected host before preparing a mixed link. Selecting workers alone now succeeds with an omitted host. A selected host without a binding now receives a diagnostic. Capability selection follows the selected source closure even when a generated symbol has the spelling of an unrelated method. [Host selection](../../proofs/lean/ViveProofs/Packages/Reselection/Hosts.lean)
- VC-007 verifies the complete generated structural key worker for each retained request. Nested products, signed and unsigned integers, octets and owned sequences share a declared traversal. The result is the exact order, equality or hash on that content, with unchanged operands and memory. For borrowed ordering, designated fields can exclude a resource payload. [Reader and hypotheses](../../proofs/lean/ViveProofs/Libraries/StructuralKeys.lean)
- S-FRAME-003 recognizes family, static, fragment, instantiate and expand directives by the first visible lexical token. Tabs, extra spaces, adjacent tuple parameters and intervening comments now reach the same expansion pass as space-separated declarations. [Directive proof](../../proofs/lean/ViveProofs/Parser/Family/Directive/First.lean)
- S-EFFECT-001 follows a forwarding chain through physical package resolution. A valid chain terminates at the selected imported or local declaration and retains its grant in the generated alias. Cycles reject. [Physical resolution](../../proofs/lean/ViveProofs/Effects/Package/Physical.lean)
- VC-005 checks the origin annotation of a programmatically supplied byte local before accepting its initializer. Omit the redundant `origins` field and keep the declared byte source. [Entry conditions](../../core/Vive/Core/Check/SlotDeclarations.lean)
- VC-013 and VC-016 verify the emitted public wrapper for multiple fresh word results, including tuple returns and ordered stores to disjoint caller objects. `renderedValue` adds the nominal ingress check. A paired product has an explicit correspondence between a C block budget and its typed Core instruction budget. [Tuple call theorem](../../proofs/lean/ViveProofs/ABI/Tuple/Call.lean)
- VC-016 adds `selectedExecution` to compare the engines selected before and after optimization. The comparison follows the serial or scheduled callable on each side, subject to its entry grants. It compares completed public slots, results and final memory, including fault cleanup. [Dispatch theorem](../../core/Vive/Compiler/Optimization/Selected.lean)

## Draft 352 / contract 365 — loan origins, sorting guarantees and archive masks

- VC-004 and VC-005 stop borrowed projections at owned positions. Draft 351 admitted a procedure that allocated an owner containing 77, placed it in `temp:Position@base`, returned the address of `temp.item` as `ref<owner>@base` and dropped `temp`. Reference reported disposal and still read 77. AddressSanitizer reported a stack-use-after-return in generated C at the first caller read. Both direct and indirect escapes now produce “reference result `result` must derive from `base`”. Return a projection from the original view, transfer an owned item, or extract a loan that already refers to the view. [Origin rule](../../core/Vive/Core/Loans.lean) · [Regression and valid callers](../../core/tests/integration/place_values/check.py)
- VC-007 connects the complete `view_sort_unstable` worker to a captured source client. On any backed word view of representable length, it terminates with a nondecreasing permutation. The proof covers both partition phases, the median of three, shorter-side recursion, the insertion credit, reversal and heap fallback. The reader also verifies the declared key projection and generated comparison of records with nested signed or unsigned integer keys. With successful preflight, sorting succeeds exactly for a view of length at most one or a view whose elements all decode. The `order_rows` client orders complete records by `(page, line)` and preserves the accompanying stamp. [Sort certificate](../../proofs/lean/ViveProofs/Libraries/IndexedSort.lean)
- VC-005 reserves octet loan materialization and restoration for call elaboration and concrete rechecking. A configured declaration previously could release the region before a later byte read. Pass the octet buffer or window as the actual argument. The compiler checks the live lender when it restores the region. [Reproducer](../../core/tests/unit/CoreTyping.lean)
- VC-012 rejects package method rows that disagree on the presence of a generic default, even when the exact implementation agrees. Link contributions with a coherent default. The reader rejects either ordering of incompatible archives, and successful merges give the same selection across permutations. [Method merge](../../core/Vive/Compiler/Package/Admission.lean) · [Coherence theorem](../../proofs/lean/ViveProofs/Packages/Resolution/Compatibility.lean)
- S-FRAME-001 and S-FRAME-003 describe continued literal family tables, including tuple cells on later lines. The reader now accepts the documented trailing comma when the row list starts and ends between separate bracket lines. A body-level table can also keep its first or last item on the bracket line. Static templates may supply an ambient precision or a provider effect name. The grammar also describes read and order attributes, paired record roles, sealed variants, indented closures and compact shift operands in calls. [Source grammar](../../surface/spec/grammar.ebnf)
- VC-001 and S-FRAME-003 connect the original character sequence of a decimal floating column to the nearest-even representation of its exact signed ratio, including large-exponent shortcuts. The same candidate bits satisfy the generated C header token’s exact-value condition. [Column and header theorem](../../proofs/lean/ViveProofs/Arithmetic/Floating/Decimal/Columns.lean)
- VC-012 and VC-019 allow `xor64` for checked bodies with occupancy masks wider than one word. New readers also take dense masks. For a consumer with an older reader, pack the source using its compiler. An in-memory edit compares the normalized typed inputs and defers key encoding to publication. The ownership join shares the matching slots. [Package reuse](../../core/design/packages.md) · [Mask inverse](../../core/Vive/Compiler/Package/MaskDeltas.lean)
- S-EFFECT-001 follows public package forwarding to its terminal declaration and compact serialized signature. Nonempty effect names retain their order. The ordinary API preserves the difference between an omitted bound and an explicit empty bound. [Package transport](../../proofs/lean/ViveProofs/Effects/Package/Transport.lean)
- VC-013 and VC-016 add `renderedHost` for a public C wrapper taking immutable application records, text or typed slices. The [host theorem](../../proofs/lean/ViveProofs/ABI/Mapped/Host.lean) relates the issued wrapper and its selected bodies to the public Reference call under the checked runtime header, matching inputs and writable caller objects. [Coverage fields](../../core/design/checked-declarations.md)

## Draft 351 / contract 364 — persistent stores, adaptive view sorting and frame syntax

- VC-004, VC-007 and VC-013 admit persistent slot stores in C and C++ exports whose workers need auxiliary banks. A handle keeps its disposable residents on both ordinary exits. Each invocation owns and releases its banks. Reset disposes of retained values. [Queue client](../../core/tests/integration/packages/queue/) · [State admission](../../core/Vive/Core/Native/HostABI.lean)
- VC-007 uses adaptive three-way partitioning in `view_sort_unstable`. Small views use insertion, ordered runs finish directly, and reversed runs are reversed in place. A mixed range first tries a bounded insertion pass, then partitions with a depth budget and a heap fallback. A refusal can preserve earlier swaps. The [storage law](../../proofs/lean/ViveProofs/Objects.lean) proves that exchanging two loaded objects recovers both entire values and preserves all other reads in a backed view with a certified layout. [Sort](../../core/std/view_sort.vive)
- S-FRAME-001–003 describe the existing private ambient declarations and stores with a runtime byte order, such as `data.u32(big)[i] = value`. An ambient `native_expr` can specify a group of results. The other ambient expressions describe one result. The grammar also admits floating literals and dotted symbols in static rows. Use `static for k in Kind` for one name. A stray comma after `k` now produces a located syntax error. Replace malformed `Kind::+` or `Kind::"Red"` with a declared member such as `Kind::Red`. [Grammar](../../surface/spec/grammar.ebnf) · [Family reader](../../core/Vive/Surface/Frame/Family.lean)
- VC-012 and S-BUILD-006 share a generated span helper when its name, header and body match an earlier helper in the same physical module. The first source location is retained. A conflicting body still goes through duplicate checking. [Helper collection](../../core/Vive/Surface/Export/Sharing.lean)
- VC-016 and VC-017 allow a nested loop worker in the same C unit to receive the target variants requested by the driver. The ambient packed emitter stages observed arithmetic and output together. [Target selection](../../python/README.md) · [Emitter](../../core/Vive/Core/Native/LoopLanes.lean)
- VC-018 and VC-019 refresh physical locations in cached loop and bounds reports after a source line moves. Ordinary native builds can reuse a plan whose semantic inputs still match. [Edit cases](../../core/tests/integration/packages/edit_plans.py)
- S-EFFECT-001 follows a declared effect list through a public forwarding chain to both the API result and the input to its fingerprint. VC-013 relates an issued mapped C wrapper’s reply to `runHostObserved` at every budget, given a checked runtime header, matching caller representation and valid objects. [Effects](../../proofs/lean/ViveProofs/Effects/Api/Frontend.lean) · [Packet equivalence](../../proofs/lean/ViveProofs/ABI/Mapped/Host.lean)
- VC-001 and VC-016 support packed checked 32-bit conversions, with arithmetic inputs masked before the operation in an inactive lane. For example, a skipped division computes `0 / 1`. The range analysis covers sign-extended integers and the truncation boundary at −2³¹. [Ambient operations](../../core/design/ieee/README.md)
- VC-019 batches loop-entry bounds by proof slice and streams the selected checked bodies and native recipes during package planning. `python -m vive.stage --timings stage.json` reports staging costs, including rendering, separately from native compilation. [Package planning](../../core/design/packages.md) · [Timing fields](../../python/README.md#stage-sources-for-a-c-or-c-build)
- S-FRAME-001 and S-FRAME-003 now describe indented multiline family tables, including tuples with cells split at a comma and several rows per line. [Family rows](../../surface/spec/grammar.ebnf)
- S-FRAME-001 includes the indented `else if` chain, tuple arms in a match and provider symbols formed by family substitution. [Indented syntax](../../surface/spec/grammar.ebnf)
- S-FRAME-001 includes control statements in fragments, inline conditional transfers to `break`, `continue` or `goto`, and constructor arms with a nonempty list of payload bindings. [Logical statements](../../surface/spec/grammar.ebnf)
- S-EFFECT-001 reports `S_SYNTAX` at malformed effect-list punctuation, such as the stray comma in `!{,spawn}` or the closing brace in `!{spawn,}`. Use `!{spawn}` for the singleton bound. Unknown or repeated names and repeated annotations raise `S_EFFECT`. [Reader and exact diagnostics](../../proofs/lean/ViveProofs/Parser/Declarations/EffectDiagnostics.lean)

## Draft 350 / contract 363 — local imports, split headers and indexed sorting

- VC-003 and VC-008 check both successors of a configured total fork. Redirecting the unstarted edge past initialization used to admit a graph that read a vacant result when launch was denied. Admission now rejects the first return requiring that result. Direct both edges to the first worker as the authored form does, or make the unstarted destination valid with the original inputs. [Transfer rule](../../core/Vive/Core/Check/Refusals.lean) · [Policy-independent typed execution](../../proofs/lean/ViveProofs/Execution/Image.lean)
- VC-012, VC-017 and S-BUILD-006 add `[native] local` for selected C hosts to import eligible callees across package boundaries. `split_headers = true` separates stable declarations and code macros from inline bodies grouped by source. `package.h` includes every generated header. [Local imports](../../core/design/packages.md#compile-a-host-export-with-its-callees) · [Header output](../../python/README.md)
- VC-005 and VC-007 add `view_sort_unstable` over a borrowed mutable view. The [shared indexed algorithm](../../core/std/indexed_sort.vive) uses bounded insertion and heap fallback. Each element exchange validates both values before writing. A rejected read can leave earlier exchanges visible. [Typed client](../../core/tests/integration/object_views/access.vive)
- VC-001, VC-016 and S-FRAME-002 permit a packed ambient loop with exact word-to-binary64 conversions and eligible signed casts for truncation. An ineligible lane resumes the original loop with restored floating status. The [braced and indented grammar](../../surface/spec/grammar.ebnf) describes both `with ambient` and a nonempty comma-separated list of places for `drop` or `clear`.
- S-LEX-001, S-INFER-001 and VC-012 use the visible source spans for imports, signature inference, family expansion and namespace or arithmetic directives inside mixed modules. A left-margin directive inside a multiline Surface comment is hidden. Tokens after the closing marker retain their source positions. All private helpers generated by an embedded frame join the surrounding module. [Comment cases](../../core/tests/integration/source_forms/frame_places.py)
- S-FRAME-003 preserves shorthand calls in a body that iterates a named code family, including subsequent statements. The [macro reader](../../proofs/lean/ViveProofs/Codes/CHeader.lean) checks the emitted C tokens of each row against the lexical family and proves both lookup modes agree with that row. It covers sparse integers, exact floating constants and arbitrary byte labels.
- VC-018 reports the original position when a logical header is truncated and locates a rejected procedure at its source signature. Empty or incomplete headers produce a located diagnostic. [Parser cases](../../proofs/lean/checks/ModuleGraph.lean)
- VC-016 and VC-017 size grouped ambient observations from the proven word bounds and use stable package worker names across export edits. [Packed emitter](../../core/Vive/Core/Native/LoopLanes.lean) · [Placement cases](../../core/tests/integration/packages/edit_plans.py)

## Draft 349 / contract 362 — byte keys, scoped operators and ordered results

- S-FRAME-003 adds `lookup operation by field` to select a bytes column with distinct nonempty decoded keys. Omitting the selector matches the member spelling. The [selected-worker theorem](../../proofs/lean/ViveProofs/Codes/Lookup.lean) proves termination and exact success or refusal for every borrowed input. A body-level `static for name in Family` visits visible names in declaration order and substitutes them into member and procedure names. [Examples](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)
- VC-001, VC-013 and S-FRAME-002 add [lexical ambient blocks](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision) for concrete floating infix arithmetic and comparisons. Grant the containing file. Each operator has the host semantics of its private ambient leaf. Repeated calls in a loop can reuse fresh scalar results after publication.
- VC-002 stages every earlier scalar operand before a later tuple operand can edit it. A call with repeated fresh byte destinations restores descriptors in formal order, including vacancy on the selected exit. Native and Reference now agree when the callee writes them in reverse order. [Tuple cases](../../core/tests/integration/source_forms/logical_calls.py) · [Byte result cases](../../core/tests/integration/optimizer_tools.py)
- VC-004, VC-005 and S-FRAME-002 support [indexed buffer fields](../../core/tests/integration/objects/storage.vive), including nested arrays and a root reached through a record. A checked `edit.call` can publish fresh results on success. Ordinary refusal preserves the resident with its latest edits.
- VC-004 and VC-013 add [state_install](../../core/std/slot_state.vive) for a retained `slots<T>` handle. A failed reserve or occupied slot disposes of the incoming item and preserves the previous resident. [Queue example](../../core/tests/integration/packages/queue/)
- VC-012 and VC-015 match an embedded Surface body through its visible closing brace before consuming the Core `end` marker. Sources using `end` inside a comment or as an identifier, a tab after `surface`, or a trailing Core comment now load through the same lexical rule. [Embedded source proof](../../proofs/lean/ViveProofs/CoreSyntax/Embedded/Opening.lean)
- S-INFER-001 propagates the shared operand and result word type through a packed lane call. A nested private helper now receives the caller’s known constraint in either declaration order. [Inference cases](../../core/tests/unit/SurfaceInference.lean)
- VC-012 and VC-019 permit reuse of unchanged checked package bodies and their established word permissions. Target cloning includes private workers used by a single caller. [Worker prototypes](../../core/Vive/Core/Native/WorkerPrototype.lean)
- VC-012 resolves record shapes through the transitive file import closure, including an alias of an imported nominal type. Retained package bodies are checked in their authored call scope. [Import cases](../../core/tests/integration/packages/mixed_check.py)
- S-INFER-001 and S-BUILD-006 resolve packed `lane` intrinsics inside numeric schemes. In the absence of an import alias named `lane`, the primitive gets a distinct compiler key and the diagnostic keeps the original spelling. An aliased module and the intrinsic can coexist. A required scheme using the intrinsic can run from the archive. [Scheme checks](../../core/tests/unit/SurfaceInference.lean)
- VC-013 provides a move-only `vive::slot_state` in C++ headers. `reset()` and destruction dispose of the resident, and a moved-from handle can be reused. VC-017 permits a sole C host caller, its worker and its private helpers to share a native object. Shared handles and referenced archive workers follow their own placement rules. [Package guide](../../core/design/packages.md)

## Draft 348 / contract 361 — code attributes and native borrows

- S-FRAME-003 adds [explicit code values and membership](../../surface/spec/SPEC.md#s-frame-003). Write `Name=value` to assign an unsigned word and `tag in Family::*` to test the complete family. Unassigned names follow the previous value. An [attributed family](../../surface/spec/SPEC.md#attach-columns-to-a-code-family) uses consecutive row indices, numeric tables and byte labels for a C macro. Its archived name index preserves the original tags.
- VC-001 and S-FRAME-002 reject a bare minus sign in a signed decimal position. Older readers decoded it as zero. Write `0` or `-0` in the affected endpoints, operands and arguments. [Signed reader](../../proofs/lean/ViveProofs/Text/Signed.lean)
- VC-002 expands refusal shorthand only for operations with continuations. Replace a malformed `branch ?` with an ordinary branch naming its successors. A label named `else` used to allow the malformed instruction to resolve. [Direct instructions](../../proofs/lean/ViveProofs/CoreSyntax/Refusal/Expansion.lean)
- S-EXPR-001 distinguishes `x < y >> (z)` from a type application with nested angle brackets. The S0 grammar describes explicit type arguments on logical calls and numeric chains in range bounds, including `x in y +% 1 .. z`. A multiline static list in a logical procedure expands before call parsing. [Grammar](../../surface/spec/grammar.ebnf)
- S-INFER-001 propagates known scalar replacement types to private signatures. Assigning a result to a known field and using a replaced local later both supply constraints. The checker revisits a missing receiver type when it becomes available. [Examples](../../core/tests/unit/SurfaceInference.lean)
- VC-005 and VC-007 resolve a paired unpack through the exact payload field carrying each view. An incomplete programmatic pair fails at resolution. VC-012 reserves origin-qualified private names before float family expansion. An instance whose generated name collides with an existing worker is rejected. [Name reservation](../../core/Vive/Core/SourceScope/Names.lean)
- VC-003 and VC-004 allow an occupied sparse slot to be lent to an edit handler. A miss or vacancy skips the handler. A map hit retains edits to the resident value across either ordinary handler exit. [Stored edits](../../core/std/owned-collections.md) · [Slot proof](../../core/Vive/Core/ExclusiveSliceBounds.lean)
- VC-007 and VC-013 admit [segmented byte inputs](../../core/tests/integration/native_assembly/segments.vive). A `slice<bytes>` borrows the descriptor array and each nonempty read-only region. Its C entry enforces separation from all writable inputs and results. S-FRAME-002 also supports [inline-array field updates](../../core/tests/integration/object_views/README.md) through checked copies and exchanges.
- VC-013 and S-BUILD-006 admit a reachable assembly leaf for an [inline package export](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller) under the exact `asm:origin` grant. The caller’s architecture, features and disable flag decide its availability. A target-only, argument-free and result-free leaf can probe this availability. Plain internal value records may use the compiler’s internal layout.
- VC-013 permits exports of the same built package to share a retained `slots<T>` handle when their nominal resident type matches. Dispose the handle before unloading the library. [Stateful package exports](../../core/design/packages.md#keep-private-state-between-c-or-c-calls)
- VC-001 and VC-007 add [binary16 row conversions](../../core/std/binary16_rows.vive) for in-place narrowing and paired expansion. The ambient `min_first` and `max_first` functions retain the first operand on ties and unordered comparisons.
- S-FRAME-002, VC-005 and VC-007 add [checked typed projections](../../core/tests/integration/object_views/README.md). A nested indexed write captures its indices before the right-hand side, then checks the current enclosing row and edits only its endpoint. A nested read captures the enclosing value before a potentially mutating index. A mutable projected view retains its parent’s origin and authority.
- VC-003 and VC-007 extend `edit.call` to [typed mutable view elements](../../core/tests/integration/object_views/access.vive). The handler receives a validated snapshot. Success and refusal both write its fields back. A fault skips writeback.
- S-FRAME-003 admits a decimal or exponent spelling for a floating code attribute. Indexing produces the declared `f32` or `f64` with the directly rounded bits. A raw Core table exposes those bits as a word. [Schema](../../surface/spec/SPEC.md#attach-columns-to-a-code-family)
- VC-005 and VC-016 preserve backing identities through SSA substitution. In the copied-array regression, a slice opened from a copy now returns the original 7 after an exchange writes 99 to the original array. Native previously returned 99. Recompile callers to obtain the corrected result. [Regression](../../core/tests/integration/objects/packets.vive) · [Loan source theorem](../../proofs/lean/ViveProofs/Typing/Allocation.lean)
- VC-009 and VC-013 cover [pthread cancellation in copied-owner and Rust borrowed exports](../../core/bench/concurrency/owned-channel/mask_host.c). The generated mask protects retirement and result staging through the return of a cancellable provider or joined worker. Recompile the wrappers to obtain the corrected lifetime.

## Draft 347 / contract 360 — named codes and source resolution

- S-LEX-001 gives physical byte operands their own [lexical class](../../surface/spec/SPEC.md#s-lex-001). The grammar now includes existing `\xHH` byte literals in family constants, membership sets, frame expressions and match arms.
- S-LEX-001 selects the mixed lexer at an actual procedure declaration. In a value module, a parameter, procedure or module named `proc` used to enable physical `#` comments. Use `//` for a value-source line comment. [Lexer](../../core/Vive/Surface/Syntax.lean)
- VC-002 and VC-015 reject stray `else` on value assignments and typed bindings. Write `y = x;` or `y:D := x;`. An outcome binding can handle an alternative with `Done := probe(x) else { return x; }`. An empty braced match now diagnoses `S_SYNTAX` at its opening brace. Give an arm for each outcome. [Parser cases](../../core/tests/unit/SurfaceInference.lean)
- S-MODULE-004 reads one import alias and one forwarded member. To forward `c` from `import a.b;`, write `f=b.c();` or choose an explicit alias. An extra dot now fails during parsing.
- S-INFER-001 allocates a fresh binding for each pattern field before its type is known. A payload shadows any same-named outer place during private inference. S-FRAME-002 preserves field selectors, layout names and variant tags when a local name is remapped. [Private inference](../../core/tests/unit/SurfaceInference.lean) · [Selectors](../../core/tests/integration/source_forms/frame_places.py)
- VC-002 and VC-005 capture an advancing field cursor before evaluating a value that edits the cursor. To use the updated cursor as the write offset, evaluate the value on a separate line first. [Cursor example](../../surface/spec/SPEC.md#s-frame-002)
- VC-002 and VC-018 preserve positional operands named `with` or `else` through call printing and specialization, and trace diagnostics for generated instructions back to authored tokens. [Positional calls](../../core/tests/integration/source_forms/check.py) · [Diagnostic proofs](../../proofs/lean/ViveProofs/Diagnostics.lean)
- S-FRAME-003 and VC-013 add [named integer codes](../../surface/spec/SPEC.md#s-frame-003). A family shares ordinals across logical bodies and an optional C macro. Append members to preserve existing values. Request a byte lookup to convert an external spelling to its ordinal.
- VC-013 and VC-017 extend [inline package exports](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller) to borrowed byte and typed views. `VIVE_INLINE_FN(symbol)` takes the caller’s local header function for a callback. `&symbol` selects the linked ABI symbol.
- S-TOOL-002 gains [checked query and report properties](../../proofs/lean/ViveProofs/Signatures.lean) after package admission. The logical signature reader uses a stable sort by qualified name. Required numeric bodies are checked across the entire supplied map.

- VC-001 and VC-007 give [decimal literals](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision) their selected IEEE precision in logical procedures and ambient formulas. An unannotated decimal local uses binary64. The [binary16 library](../../core/std/binary16.vive) adds raw binary32 narrowing, and [wide division](../../core/std/word_product.vive) returns a word quotient and remainder.
- VC-002 permits [fallthrough](../../core/spec/SPEC.md#branches-and-calls) for `divmod` with a nonzero literal divisor, `value.eq` on the same live key slot and a binary32 or octet import from a fitting word literal. Existing explicit refusal edges remain valid for these cases. [Reference proof](../../core/Vive/Core/Reference/Refusal.lean) · [Slot allocation proof](../../proofs/lean/ViveProofs/Typing/Allocation.lean)
- S-FRAME-002 admits [indexed field paths](../../core/tests/integration/object_views/README.md) on typed views. A write snapshots the index, evaluates its right-hand side, then checks and updates the destination. A failing right-hand side retains its prior effects.
- S-FRAME-003 resolves a qualified code after substituting a [static row](../../surface/spec/SPEC.md#s-frame-003), including interpolation of part of a name. In an [assembly template](../../core/tools/native.md), use `|>` for braced substitutions and `|` for literal text.

## Draft 346 / contract 359 — loan origins and source markers

- VC-003 and VC-005 now check the [loan origin written on a typed exit](../../core/spec/SPEC.md#field-paths-and-returned-loans). A declaration of `found?:ref<word>@left` used to accept `ok = found:ref<word>@right` and silently return a loan from `left`. Write `ok = found` to inherit the formal’s origin, or repeat `@left`. Distinct per-exit roots require separate result slots. [Regression](../../core/tests/integration/source_forms/check.py)
- S-INFER-001 rejects a private parameter such as `x@` where the parser used to discard the marker. Use `x` for an inferred type, or name the type and its required origin. [Parameter syntax](../../surface/spec/SPEC.md#s-infer-001)
- S-FRAME-002 rejects an orphaned place marker and an initializer delimiter after grouped locals. Replace `places ? x:word` with `places x:word` and `let a b = =` with `let a b`. The output group `-> ? x` can carry the marker. [Frame cases](../../core/tests/integration/source_forms/check.py)
- VC-016 preserves the original operand slots of [structural key operations](../../core/spec/SPEC.md#call-frames-and-ownership). This restores ordinary admission for a hash of a copy while the original is borrowed and preserves both comparison exits. An in-place hash records its input slot on the generated snapshot, including when the worker is stored in a package. [Snapshot client](../../proofs/lean/CheckExamples.lean)
- S-MODULE-001 and VC-018 now locate an unavailable imported module at the qualified use with `S_IMPORT`. Supply the imported module under the [entry’s project root](../../surface/spec/SPEC.md#s-module-001).
- VC-002 and VC-014 capture the lower bound before evaluating the upper bound of a logical range. If evaluating the upper bound changes the slot used for the lower bound, the first index now uses its earlier value. To start after the edit, evaluate the upper bound on a separate line before the loop. [Source and native case](../../core/tests/integration/source_forms/logical_calls.py)
- VC-013 supports an exclusive pointer for an edited `repr C` product or fixed array. To expose an edit, declare `edit x:T`, pass the original object by address and regenerate the C header or Rust binding. Callers retain writes that precede refusal. Fresh results are published on success. A scalar input still travels by value and remains subject to the draft 345 preservation check. [Native signatures](../../core/tools/native.md) · [Packet client](../../core/tests/integration/objects/client.c)
- VC-013 and VC-017 allow a package to select C exports for [inline emission](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller) through the manifest’s `[native] inline` list. The library supplies the symbol for address uses. An x86-64 assembly alternative can require a conjunction of named CPU features. Dispatch selects the first supported alternative. [Feature syntax](../../core/tools/native.md) · [Runtime cases](../../core/tests/integration/native_assembly/lanes.vive)
- VC-001 and VC-013 allow a comparison at the root of a native floating-point region. Its data pass produces a word, and the host instruction can affect floating-point flags. A predicate controlling preflight uses the ordinary worker. [Region behavior](../../core/spec/SPEC.md#native-loop-arithmetic) · [Encoding comparisons](../../core/std/ieee_order.vive) · [Binary16 conversions](../../core/std/binary16.vive)
- VC-017 and VC-019 scope cached package workers to the project and compiler paths. A package call to a granted ambient worker retains the caller’s floating-point controls. [Package build](../../core/tools/packages/build.py) · [Cache selection](../../core/tools/packages/cache.py)

## Draft 345 / contract 358 — arithmetic scope and native edit transport

- VC-001 and VC-017 apply the [definition’s arithmetic mode](../../surface/spec/SPEC.md#expand-declarations-at-compile-time) to an imported declaration family. If a caller previously supplied wrapping arithmetic, move `arithmetic wrapping` to the defining file before the family or use explicit wrapping operators such as `-%`. A directive within a family affects that instance. A statement fragment uses its expanding procedure’s mode. [Regression](../../core/tests/integration/source_forms/logical_calls.py)
- VC-013 and VC-017 reject [native exports](../../core/spec/SPEC.md#native-c-wrapper) that would lose a by-value edit. An edited product or inline array needs a wrapper. For a scalar, the compiler must establish that the input survives both exits unchanged. To publish an update, pass a value to a wrapper and return the edited local. If a refusal also needs to publish the edit, return a status and the value together. This applies to source and archived declarations. [Migration example](../../core/tests/integration/packages/check.py)
- S-LEX-001 now handles an incomplete hexadecimal prefix or separator consistently at end of input. VC-002 follows the feasible result of `divmod` with a literal divisor when inferring sparse vacancies. VC-016 exposes the [graph alignment check](../../core/spec/SPEC.md#inspecting-a-native-plan) for the graph prepared for native emission.

## Draft 344 / contract 357 — identifier spelling

The [Surface token rule](../../surface/spec/SPEC.md#s-lex-001) and [syntax probe](../../scripts/spec_grammar.py) now follow the parser's existing rules for value identifiers and frame places. For example, `then` can name a value function, and a frame can bind and read a place named `view`. This editorial correction retains the edition and contract revision because it describes the names the compiler already accepts.

## Draft 344 / contract 357 — native exports and BF16 conversion

- VC-001 documents the BF16 library's bit conversions and row operations. It uses existing words and byte views without adding a scalar type.
- VC-013 adds C linkage for C++ callers of generated headers. The units still compile as C. Surface syntax, provider obligations and the C ABI are unchanged.
- VC-017 adds `vive package emit` for host builds. Its report lists the required runtime sources. In the separate `nativeC` interface report, each export's `runtime` flag identifies a frame runtime dependency. Existing builds need no migration.

## Draft 344 / contract 356 — evaluation order and selected calls

- VC-012 fixes which value an expression observes when a later operand edits or moves its source. In `n + tick(edit n)?` the left operand is the old `n`. To read the new value, call `tick` on a separate line first.
- A replaceable generic default cannot erase the refusal path. If a branch now exposes an unhandled owner, transfer or release it on that exit. A direct provider used as a joined worker goes through the same call frame as other providers.
- VC-008 distinguishes refused launches from total forks. A total fork in Reference execution always runs both workers. Native launch rules, public signatures and the ABI are unchanged.
- [Proof coverage](../../core/design/checked-declarations.md#check-proof-coverage) now follows resolved declarations, selected calls and worker state. The journal proof identifies the write and sync the acknowledgement depends on.

## Draft 343 / contract 355 — public guarantees and concurrency

- VC-005 and VC-007 allow immutable byte fields in anchored aggregates and retain proven vacancies across helper calls. Keep the parent live when packing. Use a separate window to lend the whole byte range.
- VC-008, VC-009, SF-013 and SF-017 cover shared record loans, single-use result tickets, resource-scoped effects and opt-in deadlock checks. The KV wire and journal formats are unchanged. The example’s internal API now takes a validated request and consumes a sync receipt.
- VC-012 and VC-013 cover checked package promises and separate optional bounds summaries. Rebuild native package archives to include the mandatory resource metadata. A numeric scheme with inconsistent types can now fail when its library is checked, before it gets a caller.
- The [proof report](../../core/design/checked-declarations.md#check-proof-coverage) identifies what was certified for each entry. [Typed editor holes](../../editors/vive/README.md#typed-holes) are for drafts only.

## Draft 342 / contract 354 - composing checked procedures

- VC-001, VC-003 and VC-012 cover per-procedure word arithmetic, ordered evaluation of call-window coordinates and grouped cleanup. Moving an inherited arithmetic mode with the [editor](../../surface/EDITING.md) pins it in the destination.
- VC-005 and VC-007 carry the exact parent of a borrowed iterator through authored helpers. Name `@parent` when several views match. The [Reference proof](../../core/bench/resource/README.md) covers ordinary call frames and separately checks the deque read algorithm.
- VC-008, VC-009, SF-013 and S-TASK-001/002 cover lexical observations, adjacent mutable windows, isolated callbacks, and independently scheduled jobs. Each started job returns its own outcome. The original pair studies remain historical measurements.
- VC-012 and VC-013 separate public permission from optimizer facts and native trust. [Coverage and call inspection](../../core/design/checked-declarations.md) identify the scope of each check.

Rebuild packages containing shared `view` parameters over finalized resources. In a handwritten Core implementation of such a member, replace the former full owner input with `ref<T>` and reuse that view. Surface caller syntax is unchanged. Package clients can now acquire an anchored resident and lend it to another package's helper.

Rebuild precompiled packages together to carry the inferred isolation and per-argument bank permissions. `shared_with` callbacks that intentionally call native code or synchronize now need an explicit guard. Workers cannot use storage with an implicit native provider. A native total fork that can interact stops on launch failure. Use fallible `parallel` to recover its inputs. These effect summaries add no runtime checks to a permitted worker.

## Draft 341 / contract 353 - initialized cells and resident field exchange

VC-005 and VC-007 cover shared loans of `cell<T>`, consuming extraction, and direct exchange of a field in exclusive sparse storage. Framed Surface procedures use the same operations and cleanup rules. The scalar frontend, scheduler model and public C object layouts are unchanged. `Box<T>` keeps its source API. Rebuild native package archives together because internal boxed and variant layouts have changed. The [object tests](../../core/tests/integration/objects/README.md) exercise deep destruction, moving out of a box and refusing a map update.

Two editions used Draft 340 / contract 352. This edition preserves the typed CPU profiles and the search provider requirement. S-MODULE-011 checks calls and loans compositionally. The older search packet records its original graph restrictions. Those restrictions do not govern unrelated calls in the current compiler.

Editorial VC-014 clarification: the serial byte example uses ordinary checked
windows and calls, not an authored Plan. Both references separate recorded
outcomes and bytes from the separate O0 call-trace evidence. Structured
parallel syntax and the public Plan connector remain pending. No rule,
tool interface, edition, or reviewed source revision changes.

Editorial S-LIBRARY-030 clarification: the public deque facade already
provides a borrowed double-ended word iterator. The paired references now
give its operations, range and exhaustion behavior, exact parent
requirement and lexical close. The original deque module packet and the
later Reference and native iterator replays retain separate scopes. No
operation, admission rule or native interface changes.

The same S-LIBRARY-030 clarification records the already exposed owning
deque families separately: refusal returns the declared owner, exhausted
range drain can return ordered survivors, and both destructive finalizers
settle unread residents and free the backing. The paired readers link the
distinct range-drain and consuming-iterator replays.

Editorial S-LIBRARY-032 clarification: the existing word-map drain and
consuming-iterator bindings transfer the whole map. Empty drain finish
recovers the original capacity, nonempty finish returns the drain, and
destructive finalizers free the backing. The private pair replay does
not expose `drain_next` or `into_next` in public `std.hashmap`.
The earlier switch to Fibonacci placement changes physical buckets and can
change scan order, which was already unspecified. The paired reference
links the original placement-dependent histories separately from the
current-provider wrapped-chain cases. This adds no ordering guarantee.

Editorial VC-007 clarification: both references describe the existing
`std.hashset` facade, including dense capacity, exact word-set outcomes,
the discarded physical insert-refusal slot, and the two backing
allocations. Generic Core set operations remain a separate interface.

Editorial VC-007 clarification: `std.vector.dedup`, `std.vector.resize`
and `std.deque.resize` are existing word bindings, not generic callback
or owning-seed APIs. The paired text records adjacent-run semantics,
reserve-before-fill and the separate Core-only resize replay.

Editorial byte-facade clarification: document ordinary `std.bytes`
fill/reverse separately from Core-backed comparisons, and specify the
existing borrowed `std.utf8` length, prefix and step outcomes. Invalid
encoding is not a geometry or provider transport fault. No ABI or
admission change.

Editorial scalar/view clarification: `std.be` and `std.le` specify
short-before-fit refusal and exact field extent; `std.words` distinguishes
checked sum and first match from sorted search; `std.order` preserves the
selected domain's comparison. These existing ordinary Source definitions
add no Core or ABI interface.

Source-review correction: the borrowed deque uses the complete
`deque_into_iter.vive` provider root, not only the imported ring primitives.
The old byte/word graph budgets describe their retained cohorts.
S-MODULE-023 still requires the selected provider's exact call contract
under current composition. No admission behavior changes.

Editorial VC-013 correction: native square root may select the strict
Clang builtin when the checked plan excludes a domain error. The
math-`errno` fallback and the host admission rules remain in force.
Surface's existing floating-environment boundary is unchanged.

Source-review corrections for VC-007/013/014: distinguish nonfaulting
ordinary-specialization forwarding from open callback duties; distinguish
word-facing borrowed Rust entries with internal floating arithmetic from
the owning rejection; name both reserved sparse helpers; and label the
private traversal bridge's index tape as host-side evidence. No new
public entry, traversal selector, edition or reviewed revision.

Editorial S-TASK-001 / VC-008 clarification: the exact Bytes formal can
serve either worker, but Words is captured once by each worker from the
same incoming formal. Distinct roots and mixed Bytes/Words refuse during
Source checking. The original qualification pins and the later
exact-root replay remain separate. No task ABI or contract revision changes.

Surface S-LOAN-001 / S-LIBRARY-030 clarification: an anchored resident has
no `.value` projection. Each acquisition must explicitly select a checked
provider, even if another acquisition has already established the role.
The exact carrier and parent remain required. VC-005 and Core ABI are unchanged.

## Draft 340 / contract 352 - provider-backed search queries

S-LIBRARY-044 adds `std.search.lower`, `upper`, `find` and `bounds` over
readonly word spans through private named-sum prototypes bound to the Core
`lower_bound`, `upper_bound` and `binary_search` procedures (the std.utf8
pattern). lower and upper are single-exit total queries with unreachable Err arms;
find returns the flat Search outcome whose reachable Err carries the
insertion index (the Core binary_search publishes the position on both
edges). BREAKING supply change: checking any std.search importer now
requires the search provider, admitted through the S-MODULE-011
provider-leaf extension. The
[qualification](../../surface/tests/stdlib/search-provider/QUALIFIED.md)
records the reused-history replay and the provider-adoption evidence.

## Draft 340 / contract 352 - typed CPU programs

Value functions, braced logical procedures and physical frames share checked calls across module and package boundaries. Recursive calls, nested marked propagation, generic storage, returned loans, typed workers and interface dispatch use the selected procedure's contract. Earlier scalar-only experiments had restrictions on entire graphs, calling patterns and expansion size. Those restrictions no longer govern ordinary composition. S-FRAME-002 and S-MODULE-023 describe the change. Older rule IDs and evidence remain available in the [previous Surface](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md) and [Core](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/core/spec/SPEC.md) editions.

Fixed-width integers, range storage, aligned C products, arrays, object views and packed words extend VC-001, VC-005 and VC-007. VC-003 through VC-013 also cover resource composition, task outcomes, synchronization, concurrent scoped providers, callbacks and borrowed plugin tables. Native programs, debug information, editor integration and the release workflow affect VC-015 through VC-020. VC-014's traversal Plan remains separate. All SF and RP mappings survive.

**Migration.** Keep public contracts explicit and check both success and refusal paths. Remove callers' reliance on former size or topology refusals. A recursive or large inline request can produce shared calls. Regenerate native declarations and package archives when moving to the new compiler. Select OS and synchronization modules and grant their exact origins in the final package. The [compatibility policy](CPU.md) lists targets, upgrade steps and the CPU conformance command.

## Draft 339 / contract 351 - checked hashmap entry procedures

S-LIBRARY-043 adds `std.hashmap.remove_entry` and `std.hashmap.take_entry`
returning the stored key and value through the flat Removal named outcome
(Ok first, Err(Empty) second). remove_entry adapts one copied scalar value
onto one loan-free retained ref<word> formal of an edit-owner provider
operation; the emitter copies the value into a call-scoped home and closes
reference and home on both edges before any Source arm. take_entry binds
through the plain word path. Neither procedure allocates; the map is
retained on refusal. The adopted bindings add no Core or ABI requirement.
The [qualification](../../surface/tests/stdlib/hashmap-remove-entry/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 338 / contract 350 - provider-backed bytes comparison

S-LIBRARY-042 adds `std.bytes.equal` and `std.bytes.compare` through private
named-sum prototypes bound to `byte_equal` and `byte_compare` (the std.utf8
pattern). Both Core procedures are single-exit total queries; unequal lengths
never compare equal. BREAKING supply change: checking any std.bytes importer
now requires the byte-order provider, admitted through the byteProviderLeafDAG
graph profile (S-MODULE-010 extension). The
[qualification](../../surface/tests/stdlib/bytes-comparison/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 337 / contract 349 - checked deque remainder verbs

S-LIBRARY-041 adds `std.deque.rotate_left`, `rotate_right`,
`make_contiguous`, `swap_remove_front`, `swap_remove_back`, `truncate` and
`clear` for concrete word deques. Rotations refuse a count above the length
before any mutation and are head-only on a full ring; make_contiguous
reorders in place with its ordinary Err structurally unreachable;
swap_remove variants return the displaced resident or Empty; truncate drops
the logical suffix without moving the prefix and leaves a beyond-end request
unchanged; clear truncates to zero, resets the head and retains the backing,
its Err arm unreachable. The adopted bindings add no Core or ABI requirement.
The [qualification](../../surface/tests/stdlib/deque-remainder/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 336 / contract 348 - checked deque edit verbs

S-LIBRARY-040 adds `std.deque.swap`, `std.deque.remove` and
`std.deque.insert` for concrete word deques. Swap exchanges two logical
residents without moving the ring head or allocating, refusing out-of-range
indices before any mutation and treating equal indices as a no-op success;
remove preserves order by shifting the hole toward the nearer endpoint and
returns the displaced value or Empty; insert refuses an index beyond the end
before growing or moving any resident and retains the item and deque on
refusal. Core names the formals left, right, index and item; scalar matching
is by name. The adopted bindings add no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/deque-edits/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 335 / contract 347 - checked vector edit verbs

S-LIBRARY-039 adds `std.vector.swap`, `std.vector.clear` and
`std.vector.truncate` for concrete word vectors. Swap refuses when either
index is outside the live length before touching any resident; clear truncates
to zero retaining the backing without allocating; truncate drops the suffix in
order and leaves a beyond-prefix request unchanged, with unreachable clear and
truncate Err arms. Core names the formals i, j and length and scalar matching
is by name. The adopted bindings add no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/vector-edits/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 334 / contract 346 - checked deque capacity reservation

S-LIBRARY-038 adds `std.deque.reserve` and `std.deque.reserve_exact` for
concrete word deques. The existing Core policy checks the wrapped addition and
the 2^63 ceiling before any rounding or allocation, so a refusal returns the
identical ring; a fitting request is an allocation-free no-op and reserve_exact
lands on the exact required count. The adopted bindings add no Core or ABI
requirement. The
[qualification](../../surface/tests/stdlib/deque-reserve/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 333 / contract 345 - checked word-map clearing

S-LIBRARY-037 adds `std.hashmap.clear` for concrete word maps. The existing
Core drain removes every resident without requesting allocation, retains the
backing and its usable capacity, and leaves the map reusable; the declared
Err arm is unreachable for this checked word binding. The adopted binding
adds no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/hashmap-clearing/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 332 / contract 344 - checked word-map capacity management

S-LIBRARY-036 adds `std.hashmap.reserve`, `std.hashmap.shrink_to` and
`std.hashmap.shrink_to_fit` for concrete word maps. The existing Core frames
rehash with retained contents, keep the eight-bucket floor for nonempty maps,
treat fitting requests as allocation-free no-ops and retain the map on
refusal. The adopted bindings add no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/hashmap-capacity/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 331 / contract 343 - checked word-map membership and emptiness

S-LIBRARY-035 adds `std.hashmap.contains` and `std.hashmap.is_empty` for
concrete word keys. Both queries are total on their single ok exit, never
allocate and carry unreachable Err arms reusing Refused(0). The adopted
bindings add no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/hashmap-membership/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 330 / contract 342 - copied word-map upsert

S-LIBRARY-034 adds `std.hashmap.upsert` for concrete word keys and values.
The existing Core frame retains Map and the key/value snapshots, replaces a
present key in place, inserts an absent key and returns Done(0) or Refused(0).
The adopted binding adds no Core or ABI requirement. The
[qualification](../../surface/tests/stdlib/hashmap-upsert/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 329 / contract 341 - copied word-map removal

S-LIBRARY-033 adds `std.hashmap.remove` for concrete word keys and values.
The existing Core frame retains Map and the scalar snapshot, and returns
the removed Value or Empty(0). The adopted binding adds no Core or ABI
requirement. The [qualification](../../surface/tests/stdlib/hashmap-remove/QUALIFIED.md)
records the separate baseline and focused checks.

## Draft 328 / contract 340 - copied numeric query references

S-LOAN-007 permits one explicit numeric value input to a genuine retained
readonly refword at a registered resident producer. Exact parent/output origins,
input bijection and existing certificates remain mandatory. A copied home and
local query reference close in that order of dependency (reference then home)
on both ordinary exits before Source arms. Default-empty wordViews remains
omitted in inquiry. std.hashmap.get uses this private adapter; no Source address
syntax, Core/library/native ABI or broader authority/purity permission changes.

Actual five-tool build exits 0 in 192.457 seconds; 37 focused methods exit 0 (27.179 unittest / 27.729 supervised seconds). Runtime/supervisor exit 0 in 27.307 seconds: 44 commands, 20 Reference and 60 native observations, four maps and 12 retired ELF hosts. Ordinary O0/O2 completes first (36 commands, 20 Reference, 40 native, eight hosts), then separate O1 ASan+UBSan (eight commands, 20 native, four hosts). Five exact old hash-map case/output objects are reused, zero new histories. Added empty/present/missing/MAX/duplicate-value and scalar-snapshot assertions observe copied get without inventing new input/output cases. Original Source unsupported-reference refusal and malformed-header versus corrected legal/early-home-drop Core controls retain their own receipts. Genuine catalog mappings and selected typed guards do not establish arbitrary provider purity/hard-fault cleanup, general key families or a native lifetime theorem. Last successful accumulated full remains 3108; failed 3133 and its separate corrected 16-method focus remain distinct. The first focused run exits 1: two prior negative expectations named the wrong diagnostic stage. The earlier runtime report has 21 commands and no final exit; the completed run is separate.
See [qualification](../../surface/tests/resources/scalar-reference-residents/QUALIFIED.md) for exact pins, reused cases and retained failures.

## Draft 327 / contract 339 - checked word hash-map subset

S-LIBRARY-032 adds the five-operation std.hashmap word/word facade. Provider
selection checks actual word key/properties while preserving residual constraints;
strict decoding repairs lost checked-declaration wire requirements. Conditional,
nominal, binding and opaque selected-call requirements are not discharged or
silently dropped. Unknown/malformed entries refuse. Missing legacy explanations
remain default metadata rather than reconstructed source origins. Existing Core
machine/library/ABI contracts and Source custody rules are unchanged.

Continued five-tool build exits 0 in 124.562 seconds; the first build remains a separate -9 timeout after 360.650 seconds, not a successful build. All 66 focused methods exit 0 (39.946 unittest / 41.013 supervised seconds). Runtime and supervisor exit 0 in 58.938 seconds: 18 commands, 10 Reference and 20 native observations, two maps and four retired ELF hosts. Five new independent histories cover insertion/duplicate flags, length/capacity, scalar input snapshots and initial/growth allocation refusal, including null frees, through both call modes and native O0/O2 only. No sanitizer or stored-payload lookup observation is claimed. Original Source key-family refusal and direct 3/2 versus wire 0/0 requirement-loss receipts remain. Concrete word property checks and strict residual requirement decoding remain trusted implementation boundaries, not a general key-family or end-to-end theorem. Latest successful full remains 3108; the later 3133 failed attempt and separate 16-method correction retain their own pins.
See [qualification](../../surface/tests/stdlib/hashmap/QUALIFIED.md) for exact pins, retained baselines and coverage.

## Draft 326 / contract 338 - additive copied deque lookup

Editorial Source-library update only: std.deque.get privately uses genuine
catalog-validated deque_get[word] and existing lexical resident copied returns.
It adds no compiler/Core/lowerer/ABI or language permission and needs no build.
Eight previous public contracts and frozen vendors stay unchanged. Eight exact
original deque case objects/outputs are reused, with additional indexed reads,
front99 mutation/readback/restore and saved-copy checks; zero new histories.

Source/Core preflight and 14 focused methods exit 0. Runtime/supervisor exit 0 in 83.587 seconds: 44 commands, 32 Reference and 96 native observations, four maps and 12 retired hosts; ordinary O0/O2 completes before ASan+UBSan. All eight original deque input/output case objects are reused with zero new contexts/oracles. First/last/end/MAX/empty reads, front99 mutation/readback/restore and saved-copy checks preserve the original ring/order/allocation/refusal/finalization tuples. Actual catalog/plan checks establish exact deq loan origin, retained inputs and fresh success refword; private DequeWord/producer and the previous eight public contracts stay hidden/unchanged as applicable. Public get adds only a copied Value/Empty query; existing resident/certified copied-return logic closes references before publication. Compiler tools are unchanged and not rebuilt; no Core/lowerer/ABI/general borrowing/native owner API, fresh full/performance/size/token or lifetime theorem is claimed.
See [qualification](../../surface/tests/stdlib/deque-get/QUALIFIED.md).

## Draft 326 / contract 338 - copied resident record results

S-LOAN-006 adds validated scalar-leaf records, including nested records, to the
existing retained-view return result predicate. Certificates, full snapshots/
guards, drops and publication are unchanged; outcome record payloads and nested
outcomes remain excluded. Only the old S005 direct-record refusal is adopted.
Five NEW output behaviors use three prior numeric tuples and two new tuples,
with zero reused case objects. No lowering, Core/ABI or native-proof change.

Build and 25 focused methods exit 0. Runtime/supervisor exit 0 in 19.164 seconds: 44 commands, 20 Reference and 60 native observations, four maps and 12 retired ELF hosts. Ordinary O0/O2 completes before ASan+UBSan. Five NEW record-output behaviors use three prior numeric tuples and two new nested-mode tuples, with zero old case/output objects reused. All flat/nested fields are scored after parent replacement/get; selected valid, unselected invalid and selected invalid field guards match new literal outputs/raw/free/live expectations. Only the earlier S005 direct-record refusal is adopted; outcome-record payloads/nested outcomes/owning/edit/escape fences remain. Original and moved-score baselines retain control 0/candidate 2 and admitted control Core receipts. Existing complete snapshot/guard/drop/publication lowering and output ABI are unchanged; only the Model shape predicate changes. No new production API, Core/native ABI, full/performance/size/token or native lifetime theorem is claimed.
See [qualification](../../surface/tests/resources/resident-record-returns/QUALIFIED.md).

## Draft 325 / contract 337 - certified copied resident returns

S-LOAN-005 admits per-return typed certificates only for the sole exact ordinary
explicit retained-view parent and checked scalar/Bool/flat scalar-outcome result.
Evaluation has no output-destination forwarding; independent snapshots and full
selected guards run while live, then resident/adapter drop and outer cleanup
restoration precede publication. Sibling fallthrough retains live cleanup and
match fallthrough reflects either arm. Existing local-owned/edit/pending/viewhole,
escape, transfer, propagation, active-arm loop/resource/task/acquisition restrictions
remain; outer-loop and Core/native ABI permissions do not change.

Production find may return Found from its resident arm with unchanged public
Search/find/get API. Main eight find inputs are reused, zero new; a separate
three-NEW-case supplement uses selected 7/unselected 8/selected 8 trap, not the old
unselected prototype values. Only predecessor conditional retained-view while/
count return refusals are adopted; owned-parent return and old vendors stay.
No new result/mode/public inference or performance/native theorem is asserted.

Build and the separate prior 21, corrected 4 and production 13 focused methods exit 0. The first four-method focus exits 1 because three control setups used invalid record punctuation, unsupported nested module shape or a missing acquisition prototype; its original receipt remains. The corrected record control reaches the intended return-shape gate; nested/owning examples are earlier module/prototype refusals, not new certificate-level coverage. At runtime source 0129cb63e with compiler 1c404dd85, receiver/supervisor exit 0 in 50.377 seconds:88 commands,44 Reference,132 native,8 maps,24 ELFs. Primary 32 Reference/96 native reuses exactly eight find histories; guard 12 Reference/36 native hasthree NEW 7/8 cases. Ordinary 72 commands/44 Reference/88 native/16 ELFs finish before ASan+UBSan 16 commands/44 native/8 ELFs. Independent raw output/free/live observations agree and all hosts retire. Exact typed site certificates and selected guards precede resident/adapter closure and publication; conditional fallthrough/outer trap state and real arm-fallthrough OR remain. Prior while/count conditional view-return rows are adopted; owned-parent return, propagation/transfer/nesting and shape/escape fences stay. Production find at e14a1edf6 is byte-identical to the qualified candidate, with 13 separate production-focused methods including exact-candidate and pure-helper-return regressions; no second runtime is claimed. Public Search/find/get and provider mappings stay unchanged. No generic/public borrowed ABI, new outer-loop/Core instruction/native ABI/full/performance/size/token/native lifetime theorem follows.
See [qualification](../../surface/tests/resources/resident-copied-returns/QUALIFIED.md) for exact certificates, guard cohorts and receipts.

## Draft 324 / contract 336 - function-local count owner budgets

S-ITER-005 leaves global lexical Counts admission unchanged and projects only its
restrictive owner cap to actual count-bearing bodies: effective min(global G,C),
non-count G. Count facts come from real authored/checked numeric-instance bodies.
Normal Frontend base 4, profile-relative count caps, special global failure cap 1
and explicit raw maxima remain distinct; C>G never raises G. Existing implicit
count budget 4 versus imported/opaque budget 1 behavior is preserved. Non-count callers may
hold two ordinary owners while calling an admissible readonly count helper.
Counted-two-owner/raw-cap refusals, mode/family/scope/pending/backedge checks stay.
This does not solve per-function/reachable lexical profile selection or change
Model/lowerer/Core/ABI, provider retention or count semantics. Ten original
retained-forwarder runtime case objects are reused, with zero new contexts.
Historical production-find while rationale is clarified for this budget fix;
production code and old qualification pins remain unchanged.

Build, 88 focused methods and 23 separate count/scope methods exit 0. Runtime/supervisor exit 0: 44 commands, 40 Reference and 120 native observations, four maps and 12 hosts; ordinary O0/O2 completes before ASan+UBSan. Ten exact original transfer cases are reused, zero new histories; copied/count helpers have identical two-owner callers and final tuples. Called/unused counted helpers no longer reduce ordinary caller budget, while genuine counted-body second-owner and raw G1/C4 refusals pass actual Source/Lean/Core checks. Global lexical and failure-scope rules remain. Original global-cap Source refusal and the first fence import-setup driver failure remain separate from corrected baselines. Original observer checks trap sentinels internally and prints allocation/free/live summaries, not raw_words or free order. No Core/Model/lowerer/ABI, complete reachable-profile, full-suite/performance/size/token/native-theorem claim.
See [qualification](../../surface/tests/iteration/function-count-owner-limit/QUALIFIED.md) for actual raw/Source gates and reuse scope.

## Draft 323 / contract 335 - additive Boolean vector queries

Ordinary Source contains/is_empty return Result[Bool,Refused], preserving absence/
empty success versus ordinary query refusal. The full library inventory adds two
public functions; all prior selected APIs and provider mappings stay unchanged.
This needs no compiler, Core, ABI, grammar, build or new language permission, so
the paired edition/revision remains unchanged.

Normal Reference/native crosschecks reuse eight original find inputs (zero new
contexts). A separate genuine checked Core len-refusal fixture tests four NEW
normal/refusal scenarios through Source/Core/Reference, eight Reference
observations across both modes; it does not supply native refusal evidence.
Original frozen vendors, their API comparisons and receipts retain separate pins.
Production keeps while to avoid whole-graph count restrictions on two-owner clients.

Source/Core preflight and corrected 81 focused methods exit 0. Normal runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts, with O0/O2 before ASan+UBSan. Exactly eight original find histories are reused, zero new normal histories; candidate crosschecks contains/is_empty against find/len before identical final tuples. Separately, four NEW controlled scenarios invoke genuinely checked normal/fail-only length providers in both modes: eight Reference observations distinguish contains false and empty true from Err0, with allocation_attempts1/elements_held0/faultnull. No native query-refusal coverage follows; pre-existing empty-pop branches are separate. The first focused run failed only because the Core fixture used Surface comment syntax; its corrected header and original failure remain retained, without oracle changes. Two public Source functions are additive; original selected APIs/get mapping stay unchanged. No compiler/Core/lowerer/ABI or fresh full/performance/size/token/native-theorem claim.
See [Boolean query qualification](../../surface/tests/stdlib/vector-bool-queries/QUALIFIED.md) for distinct cohorts and actual gates.

## Draft 323 / contract 335 - production find uses existing resident reads

Editorial implementation/qualification update: std.vector.find uses private
FindWord/find_word and the existing S-LOAN-003 outer readonly while-body rule.
The word is copied in a direct fallthrough arm; equality/Found return happens
after resident/adapter closure. Search/find/get public API and get's provider
mapping remain unchanged. Eight original find inputs are reused with zero new
independent contexts; old S027/S003 pins remain intact. No new rule/revision,
compiler, Core, lowerer or ABI change is introduced.

Production deliberately retains while: a count in imported std.vector currently
selects whole-graph count restrictions/ownerLimit1 and constrains two-owner
clients. Per-function profile scoping is future work, not permission added here.

Source controls and actual Core modes pass; 77 focused methods exit 0. Runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts. O0/O2 precedes ASan+UBSan. Eight exact original vector-find cases and caller bytes are reused, zero new histories. Actual production matches the frozen resident candidate. Full public API, selected find/get contracts and get provider mapping are unchanged; a two-owner append client admits actual Core in both modes, without new native append observations. Three historical implementation-byte checks now compare genuine frozen selected APIs/provider plans; original vendors/evidence remain immutable. Compiler/Core tools are reused without a rebuild. No new language permission, Core/lowerer/ABI, full-suite, performance/size/token or native-theorem claim.
See [resident-find qualification](../../surface/tests/stdlib/vector-find-resident/QUALIFIED.md) for actual coverage and unchanged API.

## Draft 323 / contract 335 - outer readonly count-body residents

S-LOAN-004 intentionally adopts the earlier outer-count-body resident refusal
under S003's exact explicit retained-view parent and unchanged custody/certificate
gates. Existing once-captured bound, immutable cursor/type/latch and scalar
snapshots remain; active Ok arms still fall through and close references before
later work/backedges. No header/nested/edit/local-owner or wider count profile is
admitted. Exact eight prior while-scan objects and root callers are reused, with
zero new independent histories. Prior while qualification and failed literal
control/separate snapshot fix retain their own pins. No Core/lowerer/ABI, generic/
escaping/public loan, termination, performance or native theorem changes follow.

Build and 67 focused methods exit 0. Runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts. All ordinary O0/O2 cells precede O1 ASan+UBSan. Eight exact original scan case objects are reused, zero new histories; root callers are byte-identical and only scan while/index/increment becomes count syntax. The exact earlier generated outer-count refusal is intentionally adopted with actual Core checks; nested/header/edit/origin/live-arm exclusions remain. Cursor assignment rejects; mutable endpoint has an independent captured bound and complete Core admission, without claiming extra runtime observations for that variant. The prior 3108-method batch and while/failure/scalar-repair pins remain separate. No fresh full-suite, Core/lowerer/ABI, performance/size/token or native-theorem claim.
See [count qualification](../../surface/tests/resources/resident-word-count/QUALIFIED.md) for actual gates and exact reuse accounting.

## Draft 322 / contract 334 - outer readonly while-body residents

S-LOAN-003 admits repeated direct resident matches in an outermost while BODY
only for one exact explicitly typed view formal's ordinary retained policy-free
non-temporary duty, with current state equal to checked loop entry. Existing
registration/origin/readonly and live-arm fallthrough/nonloop/nontransfer rules
remain. Resident/adapter closure precedes every later statement/backedge; headers,
nested/count/edit/local-owner contexts gain no blanket permission. Outer context
resumes after a closed nested scalar loop without admitting nested-body loans.
Eight NEW sum/prefix scan contexts retain earlier snapshot/module receipts at
separate pins. No Core/lowerer/ABI, escaping/generic/iterator/public loan,
termination, performance or native lifetime theorem is introduced.

Build and 63 focused methods exit 0. Corrected runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts, eight new independent scan histories and zero reused inputs. All ordinary O0/O2 cells precede O1 ASan+UBSan. Zero iterations leave the cap3 guard unexecuted; repeated reads, copied sums, ordinary refusal prefixes, later parent mutation and the third-iteration guard trap match frozen literals. The first copied-control Core failure exposed existing scalar literal writeback; the separate fix snapshots word inputs instead of trusting val-header metadata. Frozen Sources/oracles and Core are unchanged; original non-loop Source refusal and failed runtime remain retained. No full-suite/performance/size/token/native-refinement claim.
See [scan qualification](../../surface/tests/resources/resident-word-loops/QUALIFIED.md) for exact gates and independent case accounting.

## Draft 321 / contract 333 - private resident module wrappers

S-LOAN-002 admits a private resident role/producer inside its defining Source
library and an ordinary public scalar-copying wrapper accepting a retained view
Vector. A narrow syntax candidate may defer Resolve/duty-import classification;
actual catalog registration and exact module/finalizer/call/binder/parent-duty
checks still grant admission. No ordinary pending or owner authority is inferred.
Existing resident/adapter closure and owning caller trap cleanup are reused,
without ownership/lowerer/Core or public/native Cell ABI changes. The exact eight
original lifetime objects are reused with zero new independent contexts; module
composition and cross-call guard cleanup keep their own producing pins.

Build and corrected 56 focused methods exit 0. Runtime and supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 ELF hosts. All 36 ordinary O0/O2 commands complete before eight O1 ASan+UBSan compile/run commands. The exact eight original lifetime case objects are reused: zero new independent histories. Module-private resident/producer, retained view helper, later caller mutation and inside-helper/after-caller guard cleanup pass at their own pins. Original S_OPERATION import refusal and the first test-only alpha-renaming fault remain retained. No new Core/ownership/lowerer/ABI or full-suite/performance/size/token/native-theorem claim.
See [qualification](../../surface/tests/resources/resident-word-modules/QUALIFIED.md) for actual stage/visibility scope.

## Draft 320 / contract 332 - lexical resident word loans

S-LOAN-001 adds a separate registered resident role/plan for a private local Cell
produced by explicit vector_get[word], not an ordinary owner/pending relaxation.
Exact call/binder/parent-duty certificates restrict the live resident to a direct
matched fallthrough Ok arm. Explicit numeric copies/guards and scalar branches
compose; control transfers, loops, resource calls, acquisition/tasks/nesting and
copy/store/pass/escape do not. Normal/trap settlement preserves resident-before-
adapter-before-parent ordering; Err drops only the adapter. Source authority and
complete Core reference admission remain distinct from a native lifetime proof.
Eight independent contexts and copied controls keep the old terminal refusal
and actual Core negatives separate. No public/native Cell or generic owning ABI,
full-suite, performance or native theorem follows.

Build and corrected 40 focused methods exit 0. Runtime and supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 ELF hosts over eight new independent lifetime histories. All 36 ordinary O0/O2 commands (32 Reference/64 native) completed before all eight O1 ASan+UBSan compile/run commands (32 more native). Copied/loan treatments and inline/shared modes agree with frozen literals, including inside-arm and after-arm traps. Original build failures and test-only dead-continuation probe corrections remain retained. No whole-suite, performance, binary-size, token or native-refinement claim.
See [qualification](../../surface/tests/resources/resident-word-loans/QUALIFIED.md) and [architecture](../research/resident-word-loans.md).

## Draft 319 / contract 331 - private view helper explicit result forms

S-INFER-009 extends the shared S008 eligibility predicate to explicit scalar/Bool
and nonempty flat scalar-payload named Source sum results. Exact prebody resource
facts, selected finalizer, original private/mode/AST authority, scalar value extras
and readonly/custody/profile checks remain. The finalizer's own scalar Result
contract is unchanged. No records/nested/owning/host/view results, public/mode/
result inference, count-AST/generic or resource-operation widening is introduced.
Count/Bool/Search treatments reuse the exact existing vector-find contexts;
original S008 scalar-Result and earlier behavior receipts retain separate pins.
No grammar, Core ABI/runtime metadata or native/performance claim follows.

Five-target build, 55 focused methods and runtime/supervisor all exit 0. Count, Bool and flat named Search explicit/hole pairs preserve exact inferred std.vector.Vector identity/view mode, public API and both admitted Core modes. Explicit record/record-payload controls remain supported with their annotations; omitted resource types for those returns remain refused. Public/default/edit/mode/result/count-AST and readonly mutation/consumption fences remain. Count/Bool/contextual Search baselines actually check0 with explicit types and reject2 S_RESOURCE with holes; initial unfrozen named probes used an unavailable qualified constructor, corrected to contextual ReadRefused before freezing, with original receipts retained. Runtime covers all 36 commands, 32 Reference and 64 native observations, four maps and eight ELF hosts, paired explicit/inferred inline/shared O0/O2. Three private Count/Bool/Search helper annotations disappear; size/emptiness consistency, first/last/duplicate/absent search, MAX word, later mutation and full output/raw/free/live tuples match eight exact reused vector-find histories. Zero new independent input histories are claimed; original Source/cases/observer evidence stays unchanged. The shared result-shape eligibility changes without new resource facts, mode/public/result inference, records/nested/owning/borrowed/generic returns, AST filling, Core operation/lowerer/ABI or standard library changes. No full/sanitizer, performance/size/token or native-theorem claim follows.
See [qualification](../../surface/tests/inference/private-resource-view-results/QUALIFIED.md) for actual controls, gates and reused-input accounting.

## Draft 318 / contract 330 - imported worker and post-join coverage

Editorial qualification only: S-TASK-002 and its paired edition/revision remain
unchanged. The separate module study exercises existing public worker imports,
exact public domains/private implementation visibility and parent read/store after
await. Eight original input contexts receive separately frozen postjoin-byte
expectations; these are composition treatments, not new independent inputs.
Original standalone task pins/results remain intact. No compiler permission,
API schema, Core, ABI or broader capture/escape contract is added.

Existing Source/API checks and all 47 focused methods exit 0 without compiler changes or rebuild. Imported public worker.Value/Mode contracts and private Small visibility remain exact. Both emitted Core call modes admit, retaining parent/worker source-map origins and postawait parent byte load/store anchors. A worker body edit preserves selected API but changes the complete graph revision and rejects a stale edit; a declared-effect header edit rechecks the closure and rejects stale publication. Runtime and supervisor exit 0: all 50 commands, 16 Reference and 36 native observations, two maps and four ELF hosts. These repeat the eight original main contexts plus one native-only launch denial; zero new independent input histories are claimed. Only two reached-tail expected byte arrays change for the explicit postawait read/store. Scalar results, raw sentinels, canaries, real launch/return/join counters, trap/no-start behavior and all other original expectations remain unchanged. The Reference, native host and Linux actor are byte-identical. Original standalone evidence stays separate. This is editorial qualification of S-TASK-002 under draft318/contract330, not a new language/API/ABI/permission or general join/race/performance theorem. No sanitizer/full rerun is needed for this source-only integration slice.
See [module qualification](../../surface/tests/concurrency/disjoint-byte-modules/QUALIFIED.md) for actual admission/runtime scope.

## Draft 318 / contract 330 - disjoint mutable byte task captures

S-TASK-002 admits one incoming edit Bytes parent through two exact complementary
windows in child-right/foreground-left order, using a canonical unchanged extent
conversion and one checked split snapshot. Parent/worker formals remain one edit
Bytes plus value copyables; setup may read root length and the tail may access
that root after await. Existing spawn authority, parent-result and budgets stay. Actual worker write footprints and prelaunch scalar/
geometry checks precede dispatch; all child windows settle before parent access,
selected payload guards or publication. Source Err data, Core worker trap and
unstarted launch refusal stay distinct. Visible writes are not rolled back.
The readonly incumbent remains unchanged; no general interval/capture, owning,
resource, nested/escaping permission or Core/native runtime/ABI change follows.

Corrected five-target build and 85 focused methods exit 0. Actual emitted Core admits in inline/shared modes, including the separate postawait parent-store control. The initial build exits 1 for Scope pattern/constructor syntax; the initial focus exits 1 for two new test literals (standalone API qualification and explicit length conversion). Original receipts remain; corrective commits change no intended permission or frozen behavior. Runtime and supervisor exit 0: all 50 commands, 16 Reference and 36 native observations, two maps and four ELF hosts. Eight independent main histories repeat across both call modes/O0/O2, with one separate actual native EAGAIN context repeated four times. Empty/zero/full/asymmetric splits, ordinary child Err19 data, selected child/foreground raw traps and invalid geometry match complete final bytes, result/raw sentinels and canaries. Every started child records one actual enter/return/join before API return; invalid geometry records no create attempt; native launch denial records one attempt and no worker writes/start/join. Reached traps preserve visible prefix/sibling effects without rollback. Original readonly, word/copyable task and byte-store tests remain passing; extent reassignment/alias, noncomplementary/mismatched pivots, prelaunch store and observation escape remain refused. Parent postawait stores are Source/Core-qualified only, not a new native postawait-write cohort. Both-workers-trap, arbitrary intervals, mixed/extra roots, resources, cancellation/nesting/escape and wider task graphs are not newly exercised or admitted. Core checker/runtime/ABI remain unchanged; no sanitizer/full rerun, race theorem or performance/size/token claim follows.
See [qualification](../../surface/tests/concurrency/disjoint-byte-workers/QUALIFIED.md) for exact eight-history/native-denial scope and pins.

## Draft 317 / contract 329 - concrete word-vector replacement

S-LIBRARY-031 adds a concrete Core word helper and std.vector.replace. Private
local index/item copies protect scalar actuals; checked exchange publishes a fresh
success-only displaced word. The same edited owner, length/capacity/other cells
and existing bounds-refusal preservation remain explicit. No binder live-input
publication, Core language/checker/IR, compiler, lowerer or native ABI changes.
Core library source has its own new pin, separate from unchanged compiler tools.
Eight finite literal histories keep earlier mutation/query/full evidence separate;
no generic owning exchange, escaping reference or performance/native proof follows.

The word-only vector replacement passes 46 focused methods with exit 0. Corrected Core admission exits 0 (25 procedures), actual frame query exits 0 and Source library check exits 0 (19 functions). The initial read-formal adapter fails Core admission with exit 1 and Source check with exit 2; its signature-only query exits 0 and is not admission. Those receipts remain separate. Explicit val scalar formals plus local index/item copies use existing Core convention; no compiler permission changes. Runtime and supervisor exit 0: 18 commands, 16 Reference and 32 native observations across one imported candidate, eight independent histories and inline/shared O0/O2. First/middle/last/self replacement, empty/end/MAX bounds refusal, repeated fresh old results and later mutation preserve exact output/raw/free/live tuples and caller scalar snapshots. Bounds refusal preserves original contents. The helper publishes a fresh old word only on success; native owner entry and view-to-edit forwarding remain refused. Compiler tools are unchanged and not rebuilt; Core stdlib/helper and Source alias have a separate library pin. No generic owning exchange, escaped reference, live-input publication, allocation-failure/trap/full/sanitizer, performance/size/token or native-theorem claim follows.
See [qualification](../../surface/tests/stdlib/vector-replace/QUALIFIED.md) for actual gates and retained source pins.

## Draft 316 / contract 328 - ordinary word deque module

S-LIBRARY-030 adds std.deque as an ordinary Source module over eight existing
checked word procedures. Exact public nominal/finalizer identity, acquisition/
retained-edit/consuming custody, scalar snapshots/fresh outputs and immutable
query drop rules remain unchanged. Ring order, capacity rounding and refusal
follow existing Core policy. Eight literal imported-module histories are new
qualification, not replayed direct-deque or S029 evidence. No compiler/Core,
grammar, ABI, provider, clear/iterator/generic-owning/escaping/native-owner or
full allocation/performance/native theorem changes are introduced.

The public eight-operation std.deque module passes 43 focused methods with exit 0. All eight actual Core frame queries exit 0. Runtime and supervisor exit 0: 18 commands, 16 Reference and 32 native observations across one imported application, eight independent histories and inline/shared O0/O2. Empty/rounded capacity, mixed front/back order, wrapped storage, growth, refused wrapped growth, reverse pops and denied initial allocation match exact independent output/raw/allocation/free-callback/live tuples. The direct Source item remains available after physical take; refused growth preserves four resident words. Native owner entries, cross-Source resource/equal-range domain substitution, external binding authority and readonly mutation remain refused. The existing compiler, Core producer and ABI stay unchanged; no rebuild is needed. Query ordinary Err, MAX extent/ring limit, generic/owning elements, iterators and clear are not newly qualified. No full/sanitizer, performance/size/token or native-theorem claim follows.
See [qualification](../../surface/tests/stdlib/deque/QUALIFIED.md) for actual pins and scope.

## Draft 315 / contract 327 - private explicit-view resource type inference

S-INFER-008 transports an exact prepared ordinary Source resource/finalizer fact
only into one eligible private explicit-view type hole. Discovery must determine
it before body inference/defaults; explicit scalar Result, scalar value extras,
original private visibility and no authored effects remain required. No mode or
result inference, family guessing, AST filling or count-profile authority is
introduced. Existing Source identity/readonly/custody/scope/budget and complete
Core checks remain; public/provider/generic and other owner holes stay explicit.
No Core instruction/ABI/runtime metadata or performance/native theorem changes.

Build and 60 focused methods exit 0. Initial 59-method focus exits 1 only for a new missing-result diagnostic expectation; corrected test preserves the original receipt, isolates the exact nominal conflict and adds the explicit count-profile fence. Runtime and supervisor exit 0: all 36 commands, 32 Reference and 64 native observations over eight independent histories repeated across explicit/inferred treatments and inline/shared O0/O2. Empty and populated reads, actual get refusal, denied initial/growth allocation, preserved contents, later mutation and release match independent complete output/raw/free-callback/live tuples. Exact private Vector type/view mode and public API match the explicit edition. Distinct Source nominals conflict; unresolved/scalar view holes, edit/default/public/return inference and readonly mutation/consumption remain refused. Original omitted-type AST cannot admit counted helpers. Core, grammar, lowering, ABI and production std.vector remain unchanged. No full/sanitizer, performance/size/token or native-theorem claim follows.
See [qualification](../../surface/tests/inference/private-resource-views/QUALIFIED.md) for exact gates and original refusal history.

## Draft 314 / contract 326 - retained readonly resource count helpers

S-ITER-004 admits one ordinary retained view formal beside S-ITER-002's existing
edit helpers. Canonical family/finalizer/partitions/signatures, scope exclusions,
one-owner budget, readonly/acquisition/take and existing count semantics remain.
The endpoint snapshots once and gives the index its exact nominal; no length
relationship is inferred. Ten matched finite prefix histories distinguish genuine
read refusal from early return before invalid later work. Optional std.vector.find
while-to-count refactoring preserves its API and old frozen cohort; it does not
turn prior Source-only review into execution credit. No Core/grammar/lowerer/ABI
or borrowing representation changes, MAX extent/termination/native theorem or
performance claim is introduced.

Build, 87 focused methods and all twelve Source/API/emit/Core admission commands exit 0. Focus includes the new readonly gate/fences and existing count-instance, opaque-module, imported-helper, full-word, borrow and collection suites. Runtime and supervisor exit 0: all 36 commands, 40 Reference and 80 native observations, four maps, ten independent prefix histories repeated across while/count treatments and inline/shared O0/O2. Zero count, first/last/absent results, genuine reached get Err -> ReadRefused, early return before invalid later work, MAX-limit early/refusal paths and later mutation preserve exact results, pop fingerprints, raw outputs and allocation/free callbacks. Original observer and production std.vector remain unchanged; optional production find rewrite is deferred. Existing family/finalizer/explicit-signature, ownerLimit1, scope/stored-sum, readonly/acquisition/take and depth12/13 guards remain. No Core/grammar/lowerer/ABI, general iterator, MAX-extent/termination, full/sanitizer, performance/size/token or theorem claim follows.
See [qualification](../../surface/tests/iteration/readonly-count-helpers/QUALIFIED.md) for exact pins, admission depth and scope.

## Draft 313 / contract 325 - ordinary nominal resource views

S-LIBRARY-029 admits existing ordinary opaque named all-word carriers through the
single-resource immutable adapter. Actual catalog owner classification is
revalidated even for seeded physical maps; exact Source nominal/finalizer/duty
identities never collapse to shared physical storage. S024/S026's retained exact
reference, no-loan, named-scalar, vacant-output, readonly and both-exit drop gates
remain. Existing opaque deque readers provide the finite cohort. No Core library,
checker/IR/native ABI, host/anchor/field/escaping/generic/pending/policy expansion
or global purity/callee-fault theorem follows.

Build and 53 focused methods exit 0. All twelve original Source/API/emit/Core child commands exit 0; their combined receiver then exits 1 before fence targets because the frozen mirror-query recipe expected one occurrence and the actor contains two. Original Source, recipe and failed receipt remain unchanged. Additive FENCES-CORRECTION at c03d13ccd corrects only that count; four corrected fence commands produce expected [0,2,0,2] with S_TYPE/S_RESOURCE and supervisor0. Runtime/supervisor exit0: all36 commands,32 Reference/64 native observations,four maps,eight independent histories repeated across two treatments and inline/shared O0/O2. Genuine opaque Deque queries preserve FIFO values,clear/reuse,growth/refusal and two live distinct Source nominal/finalizer identities. Actual raw outputs,backing requests/free callbacks and zero live blocks match literals. Reader ordinary Err remains unexecuted. Nominal flag negatives may reject earlier in existing resource classification; seeded-map revalidation is source-reviewed, with no fabricated positive metadata. No Core/checker/ABI, escaping/host-owned/anchored borrow,purity/fault theorem,full/sanitizer or performance claim follows.
See [qualification](../../surface/tests/resources/nominal-views/QUALIFIED.md) for actual pins and distinct gate depth.

## Draft 312 / contract 324 - indexed word-vector mutation aliases

S-LIBRARY-028 adds Source insert/remove/swap_remove aliases using existing checked
word instances and exact module nominals. Ordered insertion/removal and swap-last
removal retain the edited vector; bounds/growth refusal preserves contents.
Taking item/edit index Core slots operate on scalar snapshots, preserving Source
argument immutability. Existing fresh-word/singleton output and owner rules apply.
No compiler/Core/grammar/lowerer/ABI/provider or owner-count permission changes.
Twelve finite histories remain separate from earlier query/search/full evidence;
MAX-index and refused growth do not prove full extent/allocation exhaustion.

All 49 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 24 Reference and 48 native observations, two maps, inline/shared O0/O2. Twelve independent histories distinguish ordered insertion/removal from swap-last removal, live-end insertion, empty/end/MAX-index refusal and refused growth preserving contents. Direct std.Count/std.Value caller arguments survive physical Core index edits/item consumption; Source checks the index against an independent literal and item against a separate input, then publishes item7. Actual fresh removal payloads, ordered content codes, raw outputs, allocation/free callbacks and zero live blocks match literals. Existing observer/compiler/Core/ABI stay unchanged. Prior 3062 full remains separately pinned before these aliases; no new full/sanitizer, generic owning-element, replacement, performance/size/token or theorem claim follows.
See [qualification](../../surface/tests/stdlib/vector-mutations/QUALIFIED.md) for actual checked signatures and scope.

## Draft 311 / contract 323 - ordinary Source vector search

S-LIBRARY-027 adds std.vector.find and public Search {Found(Count),Missing,
ReadRefused}. Existing length/indexed-read queries and ordinary while/statement
matches implement first-match search without allocation, mutation or owner
transfer. Refusal stays distinct from absence. Existing index bounds and loan
closure apply; no count-loop gate is widened. No compiler/Core/grammar/ABI,
provider or capability change is introduced.

Eight literal histories include a full-word key, not a MAX extent or allocator
exhaustion test. Normal checked providers do not exercise ReadRefused; its
contract must not be reported as observed refusal behavior. Prior query cohorts
retain their original separate pins, with no performance/native theorem claim.

All 47 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 16 Reference and 32 native observations, two maps, inline/shared O0/O2. Eight independent histories cover empty/spare, first/last, duplicate-first, absence, an actual stored/searched/returned UINT64_MAX word, and later mutation after early return. Pre/post lengths and Source-validated pop order are preserved; actual raw outputs, allocation/free callbacks and zero live blocks match literal expectations. The existing C observer is unchanged. Search ReadRefused remains unexecuted with these normal checked providers. No compiler/Core/ABI change or rebuild, maximum-extent/exhaustion, sanitizer/full-suite, size/performance/token or theorem claim follows; accumulated full regression is the next checkpoint.
See [qualification](../../surface/tests/stdlib/vector-find/QUALIFIED.md) for actual gates and independent history scope.

## Draft 310 / contract 322 - checked indexed word reads

S-LIBRARY-026 extends S024 only with exactly named scalar value inputs retained
beside the single immutable resource reference. ownerViews records only that
mapped reference; old zero-extra-input plans, scalar snapshots, readonly/drop
obligations and vacancy/singleton outputs remain unchanged. A word-only Core
helper borrows/copies/drops a local element reference; std.vector.get returns a
copied Value or ordinary Empty(0), without owner transfer, mutation or allocation.
Spare capacity does not make an out-of-length index valid. No generic/owning copy,
escaping reference, lowerer, Core primitive/checker or native ABI change is added.

Build, 45 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: all 18 commands, 12 Reference and 24 native observations, two maps, both call modes and O0/O2. Six independent histories cover empty and uninitialized-spare refusal, a copied first word surviving replacement of that exact resident11->33, last/repeated reads, exact-end and UINT64_MAX ordinary Result Err with later mutation/drain/finalization. Actual raw outputs, allocation/free callbacks and zero live blocks match literal expectations; queries add no allocation. Reordered Source inputs map as [1,0] while ownerViews remains physical [0], with both emitted Core modes admitted. The original missing scalar-input bridge rejection remains retained. Optional GUARD-CONTROL is unexecuted; no new sanitizer/full-suite, escaping/generic owning-element, native owner ABI, size/performance/token or theorem claim follows.
See [qualification](../../surface/tests/stdlib/vector-get/QUALIFIED.md) for exact checked headers, pins and gates.

## Draft 309 / contract 321 - checked word-vector capacity

S-LIBRARY-025 adds an ordinary Core vector capacity accessor using the existing
immutable capacity operation, and std.vector.capacity via the unchanged S024
resource-view adapter. Capacity is an element-slot count, independent of live
length. This is new library/Source source, not new compiler tools, Core checker,
primitive, IR, ABI or borrowed-resource permission. The original owner and exact
readonly/drop obligations stay intact; earlier length/split/shrink cohorts retain
their own pins. No indexing, escaping/generic borrow, full allocation/exhaustion,
performance or native theorem claim follows.

All 41 focused methods and six Source/API/emit/Core admission commands exit 0. Runtime and supervisor exit 0: 18 commands, 12 Reference and 24 native observations, two maps, inline/shared O0/O2. Six independent histories check empty capacities0/4, exact reserve growth1->5, retained spare4, live-element shrink floor5->2 and refused contraction retaining5 with contents intact. Source ChangeRefused publishes the actual mutation Err. Actual capacity queries add no allocation; observed raw outputs, request sizes, completed free callbacks and zero live blocks match literal expectations. The capacity getter always succeeds, so its runtime ordinary Err remains unexecuted. New contraction-aware observer preserves earlier observers; compiler binaries are unchanged. No full-suite rerun, sanitizer, indexing/escaping borrow/native owner ABI, size/performance/token/native theorem claim follows.
See [capacity qualification](../../surface/tests/stdlib/vector-capacity/QUALIFIED.md) for actual gates and independent histories.

## Draft 308 / contract 320 - call-scoped resource views

S-LIBRARY-024 bridges exactly one finalized Source word-buffer resource view to
an existing checked Core immutable reference, dropping its temporary on both
ordinary exits before guards/publication/cleanup. Exact checked reference masks,
no-loan/no-extra-input and scalar word/singleton result gates remain mandatory.
The Source std.vector module gains len via existing vector_len[word]. Neither
Core nor the native owner ABI changes; general borrowed-resource values and
capacity/indexing APIs remain separate.

This also fixes readonly Source forwarding: an incoming view formal's original
identity cannot be passed for edit/take. Code relying on that gap must make a
mutating helper explicitly edit and supply actual edit authority; readonly
view-to-view helpers continue to work. No spelling change grants authority.

39 focused methods and all 12 Source/API/emit/Core admission commands exit 0. The finite matched lifecycle replay exits 0: 36 commands, 28 Reference and 56 native observations, four source maps, inline/shared calls and O0/O2. Six independent main histories repeat across two library treatments; a separate direct Count0 length-result trap contributes four Reference/eight native observations, with untouched raw outputs and actual free callbacks in reverse allocation order where applicable. The new observer distinguishes NULL frees from released backing blocks. The actual length provider always succeeds, so runtime ordinary Err remains unexecuted; Core admits both generated continuations. The original syntax-build, API-qualification expectation and clear-versus-drop failures are preserved alongside additive corrections. No full-suite rerun, sanitizer, capacity/indexing, native-owner, performance, size or theorem claim follows.
See [qualification](../../surface/tests/stdlib/vector-views/QUALIFIED.md) for exact pins, gates and limits.

## Draft 307 / contract 319 - separate shrink qualification

Editorial coverage update only: S-LIBRARY-023 and the paired edition/revision stay
unchanged. The [new eight-history cohort](../../surface/tests/stdlib/vector-shrink/QUALIFIED.md)
qualifies existing shrink_to/shrink_to_fit with a separate contraction-aware
observer. Six admission checks and 22 runtime commands exit 0, with 16 Reference
and 48 native observations, both call modes and O0/O2 plus O1 ASan+UBSan. Actual
raw outputs, copy/refusal events and zero live blocks match the independent
literals; all six ELF hosts retire. The original split cohort below retains its
own pins, checks, growth-only observer and scope. No compiler/library/Core/API
change, new rule, or fresh full/performance/native theorem claim follows.

## Draft 307 / contract 319 - checked std.vector Source library

S-LIBRARY-023 documents the ordinary production word-vector module without a new
compiler profile. Public Count/Value/Vector and singleton result domains retain
existing checked owner/binding/JSON rules; append uses S021/S022. Full API binding
admission is separate from current split/grow/refusal runtime coverage. Reserve,
append and shrink are admission-only here; contraction needs a separate observer.
No borrow/generic/owned-element/native-owner or full-word-element/exhaustion
permission is inferred. Core IR, grammar, schemas, ABI and grants are unchanged.

The maintained std.vector module admits eleven public/private word-vector bindings against existing checked Core without compiler changes. Eight actual Source/API/emit/Core checks and 33 focused methods exit 0, including exact vendored bytes/full-word API and nominal/private/provider/native-entry refusals. At source d5ff26096 with tools 6b7743067, the receiver/supervisor exit 0 in 22.181 seconds: 18 commands, 20 Reference and 40 native observations, two maps, four retired ELF hosts and ten NEW independently authored split/growth/refusal/index-bound/raw-trap histories. Exact prefix/suffix fingerprints, allocation requests/counts, denial preservation and zero live blocks agree; unchanged C observer asserts raw sentinels. This cohort executes init/push/pop/release/split; reserve/reserve_exact/append/shrink bindings are admission coverage only here. Prior append evidence remains separate. The growth-only observer cannot qualify contraction; no shrink execution is claimed. Full-word MAX is tested as index, not arbitrary full-word element or allocator-exhaustion coverage. No len/capacity borrowed-resource connector, generic/owning elements, native owner ABI, new compiler permission or performance/size/token/native proof claim.
See [qualification](../../surface/tests/stdlib/vector/QUALIFIED.md) for exact operation credit and pins.

## Draft 306 / contract 318 - export path correction

Relative `--core-library` arguments now retain their intended target when the
exported Core file is written outside the caller directory. Only the program's
emission path is anchored to its loading working directory; requested Catalog
identity, absolute paths, symlink spelling, language semantics and ABI remain.
The paired edition and contract revision do not change for this bug correction.

All-five build, 34 focused methods and five real CLI/Core checks exit 0. The
original path regression failure remains separate. See the
[bounded receipt](../research/results/relative-provider-import-linux-20261118.json).
No broad or native execution qualification is added.

## Draft 306 / contract 318 - strict retained-pair Source forwarders

S-LIBRARY-022 derives strict typed return-call wrapper/alias paths from actual
checked private pair providers. Empty declared/inferred Source effects, exact
types/formal origins and target/site-local retained-duty permission are mandatory;
external callers keep distinct local ownership. Existing Source export shorthand
is unchanged. No arbitrary body or native owner entry is admitted, and no
Provider/Pipeline/Model/lowerer/Core/ABI/schema/grant changes. Ten existing S021
histories are reused unchanged; earlier full and cleanup focus stay separate.

S-LIBRARY-022 qualifies strict checked two-owner Source forwarders and existing export aliases. All-five build exits 0; the corrected 60-method focus exits 0, with six admitted-control/refusal pairs and native owner-entry S_ENTRY. The original extra-bind negative stopped at S_INFERENCE because its unused literal lacked context; its exact row/hash and failed receipt remain, while an additive Done-typed binding reaches the intended unchanged body cap. At source 53ef6f221 with tools a97e3f1f6, runtime receiver/supervisor exit 0 in 45.914 seconds: 54 commands, 60 Reference and 120 native observations, six maps and 12 retired ELF hosts. Manual library control, explicit wrapper and imported alias reuse the SAME ten independent histories from 7ed9ce706 without changing outputs; they are composition treatments, not new independent inputs. Actual sequence fingerprints, allocation/refusal contents, donor reuse and zero live blocks agree; the unchanged C observer asserts raw trap sentinels without printing raw arrays or finalizer order. Typed immediate target/site/formal origins grant retained-formal permission only inside certified forwarders; external calls retain the distinct locally owned-duty guard. Existing Source-effect sets remain distinct from Core edit mutation. Resource-free fast path, arbitrary-body/cycle/private/native-owner boundaries, Provider/Pipeline/Model/lowerer/Core/ABI stay unchanged. Prior accumulated full keeps its earlier pins; no new full/performance/size/token/native theorem claim.
See [qualification](../../surface/tests/collections/retained-forwarders/QUALIFIED.md) for exact pins and observed scope.

## Draft 305 / contract 317 - two retained word collections

S-LIBRARY-021 adds only a private explicit two-edit ordinary-resource provider
whose checked frame is exactly two both-exit-retained word buffers. Exact name+
carrier mapping and distinct live locally owned duties are mandatory. Source
retained-formal/operand actuals remain excluded; ordinary local policy is not
changed. S-OWNER-001 gains only this narrow exception, preserving Source-body
and old single-owner behavior. Existing call plans/cleanup suffice; lowerer,
Core IR, grammar, schema, ABI, grants and public owner boundaries do not change.

S-LIBRARY-021 qualifies private explicit checked two-retained-edit word-vector bindings. The corrected all-five build and 62 focused executions (57 logical methods, including five repeated fixtures) exit 0. Six complete Source refusal pairs and reversed exact formal order retain their actual admission/refusal behavior. At source 44eebe530 with tools 6d25bb1f6, the integration receiver and supervisor exit 0 in 46.055 seconds: 36 commands, 40 Reference and 80 native observations, four maps, eight ELF hosts and ten independent histories. Manual reserve-before-transfer controls and direct append preserve receiver/donor order, growth/refusal contents, donor reuse, allocation requests/counts and zero live backing; raw guard cleanup retains the unchanged observer sentinel assertions. The first build failed on a missing import and its receipt remains separate; the additive import correction changes no predicate or frozen actor. Checked Core names/carriers/both-exit retention/no-loan checks and distinct live local Source Duty identities remain mandatory. Source borrowed formals, broader carriers/results/public ABI and Source-body multi-owner helpers remain excluded; their complete malformed-frame/retained-formal boundaries are source-reviewed rather than newly runtime-qualified. No lowerer/Core/ABI or new full/performance/size/token/native-proof claim. A later import-only cleanup at b07aaedb7 passes 57 focused methods and removes those repeats; the batch full passes 3046 executions representing 3041 logical methods at its separate recorded pins.
See [qualification](../../surface/tests/collections/retained-pair/QUALIFIED.md) for exact pins and actual scope.

## Draft 304 / contract 316 - record-payload resource consumers

S-OUTCOME-033 uses one shared scalar/validated-record match-field predicate in
expression, aggregate and resource ownership checks. Real resource graphs retain
mandatory exact site/duty/purity/mapping authority; mapping-only contexts do not
qualify. Existing vector guards, snapshots and cleanup support the consumer.
Result shapes and S032 Result-record caller-header exclusion do not change.
These are new paired actors, with no historical adoption. Lowerer, Core IR, ABI,
grammar, schemas, provider/default/effect/scope authority remain unchanged.

S033 qualifies pure library record-payload consumers at existing resource sites. The all-five build and 83 focused methods exit 0, including four complete nominal/owner/effect refusal pairs and actual resource-free admission with two denied mapping-only contexts. At source 93234db32 with tools bd6db98eb, the corrected receiver and supervisor exit 0 in 333.290 seconds: 310 expected command statuses, 64 Reference and 128 native observations, 48 maps, 16 independent histories and three provider configurations. Selected records, saved producer outcomes after retagging, selected/unselected guards, keep Err4, raw sentinels and actual B/A finalization/liveness match the independent literals. All 16 owned ELF hosts retire. The original runner failed before any targets because of one stale treatment-set label; its receipt is preserved and the one-literal harness correction changes no frozen Source/case/contract. No historical refusal is adopted. Caller headers, public/default/owner/effect/provider authority, result shapes, lowerer, Core IR and ABI remain unchanged; no new full/performance/size/token/native theorem claim.
See [qualification](../../surface/tests/resources/record-payload-consumers/QUALIFIED.md) for exact pins and observed scope.

## Draft 303 / contract 315 - private closed expression-match callers

S-OUTCOME-032 admits private value-mode scalar/scalar-Result/record/named caller
headers. Only newly admitted !scalarHeader functions self-seed the existing
whole-body pure closure, so unused callers cannot hide provider/resource work
outside a matched subtree. Old scalar resource callers stay unchanged/unseeded.
Actual Source/package public flags, Result-record header and scrutinee limits,
public ABI/default/effect/custody gates remain. Return-match controls already
normalize as statements; candidates preserve joined locals across overwrite.
Only two exact old S030/S031 caller rows are conditional adoptions, retaining
original histories. Model, lowerer, Core IR, grammar, ABI and schemas do not change.

S032 qualifies private closed-copyable expression-match callers. All-five build exits 0; 58 focused tests pass, including both exact historical caller adoptions and four paired visibility/purity/header refusals. At source 19b469524 with tools ea4798f35, the integration receiver and supervisor exit 0: 310 expected command statuses, 64 Reference and 128 native observations, 48 maps, 16 independent histories and three provider configurations. Record scores 187/231 and named scores 184/228 preserve saved joined values after overwrite; selected traps, unselected invalid work, keep Err4, raw sentinels and actual B/A finalization/liveness match independent expectations. All 16 owned ELF hosts retire. Existing scalar resource callers and public/default/header/authority gates remain; Model, lowerer, Core IR and ABI do not change. The earlier 3028-test full run predates S030-S032 and retains its separate pins; no new full, performance, size, token or native-proof result is claimed.
See [qualification](../../surface/tests/resources/private-match-callers/QUALIFIED.md) for exact pins and check scope.

## Draft 302 / contract 314 - closed copyable helper value parameters

S-OUTCOME-031 adds an independent resource-site parameter predicate and explicit
all-value declaration-mode guard. Omitted parameters still use env.isScalar,
independently of S030 result/intermediate permission; numeric/public defaults
and diagnostics remain. Existing composite snapshots/repeated actuals/whole-value
assignment suffice. Own-expression-match caller, public ABI, effect/provider and
all existing exact type/site/duty gates stay. Only the named S030 record-argument
row is a conditional adoption without historical edits. Model, lowerer, Core IR,
grammar, schema, ABI and provider authority do not change.

Original10-file packet145b21dc1 and five API/model/map contract4acef40f4 remain unchanged. Old25 expected statuses, five paired mode/caller boundaries and exact old S030 record-argument control/admission-refusal baseline pass withtools469 before permission. Implementation/tools80123b412 passes all-five build0/72.832s and56 focused methods0/32.428s, including actual defaults/modes, numeric/public/package and previous scope/helper regressions. New default fixture executes four real Frontend admissions, eight fullNone/value-only-omitted-parameter refusals, four scalar positives and one actual parsed edit-record transitive mode refusal; no fabricated checked metadata. Current receiver adopts only the exact old value-record actor while its original Source/code/bytes stay historical. At source68753599e/tools801, integration receiver/supervisor0 checks310 expected statuses:309zero and one expected missing-grant refusal,64 Reference/128 native observations/48 maps over16 independent histories/three input-only configurations. Repeated same aggregate actual, saved callee value after whole-parameter overwrite and independent caller copies/reassignment produce record216/304 and named213/301. Unselected bad work/selected raw traps/keep terminal Err preserve full results/sentinels and actual B/A finalization/liveness; all16 ELF hosts retire. Scalar totals do not expose all vector/padding words or helper call counts. ParameterAllowed defaults exactly env.isScalar independently from result/local predicates; Some opt-in checks ALL actual parsed modes.value. Record edit/view/take refuse at purity, named edit retains its higher Elaboration gate honestly. Caller/public ABI/own-expression-match/effect/provider/default numeric boundaries remain. Prior3028 full074c/tools7a4 predates S030/S031, with no new full/archive/browser/performance/token/native theorem claim. Model/lowerer/CoreIR/ABI/provider schemas unchanged.
See [qualification](../../surface/tests/resources/copyable-helper-parameters/QUALIFIED.md) for exact pins and pending checks.

## Draft 301 / contract 313 - pure aggregate-result helper reuse

S-OUTCOME-030 supplies current copyable aggregate value shapes only to the
resource-site purity caller's helper result/intermediate checks. Parameters stay
scalar; ordinary body/effects/annotations/transitive provider gates remain.
The one shared checker keeps its scalar/Result default for numeric templates and
public schemes. Own-expression-match caller and public/native ABI fences remain.
The first invalid effect control is preserved and corrected additively; its
unchanged candidate demonstrates the stronger lexical task gate, not newly
reached callee purity. Model, lowerer, Core IR, grammar, schema, ABI and authority
are unchanged beyond the narrow helper value permission.

Original7-file packet61447efec and five API/model/map contractsf5d7e1a45 stay unchanged. Main35 old-gate expected statuses pass atf5d7/tools7a4, including six selected APIs/twelve Core admissions and candidate refusals. First fence baseline passes record-argument then rejects its invalid effectful control at a stronger lexical task-authority profile; additive FENCE-ADOPTION changes only that control, preserving candidate/three other rows and withdrawing callee-purity coverage. Correctedfour paired controls/refusals pass before permission at418843b8b. Implementation469f230fe passes final all-five build0/61.017s after an initial build0/59.984s; an Option predicate preserves exact default numeric diagnostics as well as semantics.53 focused methods pass0/25.719s, including six actual default aggregate refusals/four scalar positives, numeric/public/package and resource-scope regressions. At source2e83d0b6e/tools469, runtime receiver/supervisor0 checks352 expected statuses:351zero and one expected missing-grant refusal,64 Reference/128 native/56maps over16 independent histories/two input-only provider configurations. Two-hop record/named helper results, projection-only sites, unselected invalid work and selected raw traps preserve complete results/sentinels and physical B/A finalizers/live state. All32 owned ELF hosts retire. Scalar wrappers do not directly observe every internal vector/padding word or helper call count. New ordinary terminal-refusal runtime coverage is not claimed. Caller/public ABI, aggregate helpers with own expression matches, scalar parameters and transitive effects/provider/default numeric boundaries remain. Prior full3028 source074c/tools7a4 predates this feature; no new full/archive/browser/performance/size/token/native theorem claim.
See [qualification](../../surface/tests/resources/pure-aggregate-helpers/QUALIFIED.md) for exact pins and pending checks.

## Draft 300 / contract 312 - compound scopes in outer count bodies

S-OUTCOME-029 requires both admitted standalone marked count provenance and an
independent local fact true only inside the actual outermost count BODY. It does
not repurpose iterationBody or infer local permission from global usesCount.
Headers, nested/while bodies, sites outside/after the outermost count and
modular count sites stay excluded. Later sibling statements inside the outer
count body retain its enclosing structural context after nested loops. Existing
exact duties/custody/loop edges, caller limits, profiles and budgets remain.
The old modular empty-count/post-outermost-count negative is unchanged. Two Count(endpoint)
fixture corrections and the first S_TYPE baseline remain separate from permission
and frozen runtime expectations. Model, lowerer, Core IR, grammar, Profile schema,
ABI and provider authority are unchanged.

The original11-file packetb9b440f15 remains unchanged. Main25 old-gate statuses pass withtools6c407; an extra boundary baseline first passes the unrelated-while pair then rejects its invalid Positive-domain header control with S_TYPE. Additive Count(endpoint) conversions on both sides of exactly two header recipes preserve five other rows; correctedseven paired boundary checks pass before permission at83cd40865. Firstbuild34ab exits1/9.406s on a Lean record-update layout; source-only78826afa8 flattens that update with unchanged predicates. Corrected all-five build at7a4b6cc17 exits0/71.896s and40 focused methods pass0/16.143s, including genuine default/profile/header/nested/while/post-outer-count guards and unchanged modular route fixture. At source3a195d472/tools7a4, runtime receiver/supervisor0 checks334 expected statuses:333zero and one expected missing-grant refusal,64 Reference/128 native observations and56 maps over16 independent manual histories/three input-only provider configurations. Zero/repeated iterations, break/continue, selected raw traps, in-loop/after-loop ordinary errors and terminal propagation preserve exact results/sentinels, B/A closure once, finalizer counts and no live resources. All16 owned ELF hosts retire. The count-profile fact and local structural body fact grant no general loop authority; Model/lowerer/CoreIR/grammar/Profile schema/ABI/provider stay unchanged. Prior3016 full retains its older pins; no new full/archive/browser/performance/size/token/native theorem claim.
See [qualification](../../surface/tests/resources/count-compound-scopes/QUALIFIED.md) for exact pins and pending checks.

## Draft 299 / contract 311 - admitted modular compound scopes

S-OUTCOME-028 removes only S027's module-scope route fence. The same admitted
original marked graph Profile, trusted provenance/default denial, false count/
loop flags and all exact site/duty/purity/state/nominal/finalizer checks remain.
Canonical private worker cleanup is not redirected by a root Bool finish decoy;
closed scalar public APIs grant no owner/private-helper/package authority.
Existing cleanup semantics, graph freshness and expansion budgets remain. A
separate lowerer fix recognizes qualified ordinary Err constructors and restores
already-admitted control cleanup before the Check-only permission extension.
Model, Core IR, grammar, native ABI, provider dependency and theorem boundaries
do not change. The lowerer repair retains its own pin and control qualification.
Eight inherited expectations remain distinct from new qualification;
standalone S027 receipts retain their earlier pins.

The original14-file packet33b70a86a remains immutable. Its first ordinary control admits Source/API but emitted Core rejects a live owner: linked worker.Err bypassed the raw-text Err check. Separate lowerer fix188326e2d uses preserved constructor identity; all-five build0/100.545s, corrected23 baseline expected statuses0 and14 focus0/4.598s precede module permission. Check-only permission/tools6c407d5e5 build0/100.603s. Corrected37 focus0/11.240s atc08ceee16 includes actual default/count/while refusals; first37 fixture-only missing-do compilation failure stays preserved with original RawRoute and additive CheckedRoute adoption. At source0d0eaf052 with unchanged tools, integration receiver/supervisor0 checks246 expected statuses:245 exit0 and one expected missing-foreign-grant exit1,32 Reference/64 native observations,48 maps/eight inherited manual histories/three input-only provider configurations. Two actual inspections preserve canonical worker.Lease/worker.finish and exclude caller private Bool finish as a provider. Whole outputs, raw sentinels, real B/A closure/finalizer counts/no live files pass, and16 owned ELF hosts retire. The lowerer repair and permission have separate pins; no Model/Core IR/ABI/schema change or new full, archive, browser, performance or native theorem claim.
See [qualification](../../surface/tests/resources/modular-compound-scopes/QUALIFIED.md) for exact pins and pending checks.

## Draft 298 / contract 310 - compound joins in admitted failure scopes

S-OUTCOME-027 carries the successful same-graph standalone marked FailureScopes
profile through the existing compiler route, default-denying compound policies
on other entries and excluding module/count/loop profiles. Trusted internal
provenance is not an unforgeable certificate; exact checked site, purity, duties,
errors/finalizers, producer masks and complete ordered state remain authoritative.
Existing keep/replace guarded error handling and raw-trap cleanup are unchanged.
Only two exact old keep actors are adopted without historical byte/receipt edits.
Model, lowerer, Core IR, ABI, package/provider schemas and theorems do not change.

Implementation/tools f536b14a5 passes all-five build exit0 (103.453s). Corrected47 focused methods pass exit0 (15.734s); the first47-method run had one retained receiver still expecting the second exact adopted keep actor to refuse, and that failure is preserved. At source874e8c88a with unchanged tools, the360-command integration receiver passes359 exit0 commands and one expected missing-foreign-grant exit1, with runner/supervisor exit0. It checks64 Reference/128 native observations and64 maps over16 independent record/named policy histories and four provider configurations, including raw sentinels and complete physical LIFO finalization/liveness. All16 owned ELF hosts retire. The original11-file packet cddbef88f and four additive wire/origin/observer/map inputs a13cabbef remain immutable. Old baseline25 expected statuses and two exact historical keep exclusions pass before permission. Prior3016 full retains source84a/tools474 and predates this extension; no new full, browser, archive, benchmark or native-theorem result is claimed.
See [qualification](../../surface/tests/resources/compound-failure-scopes/QUALIFIED.md) for actual pins and pending checks.

## Draft 297 / contract 309 - compound sites preserve ordered duties

S-OUTCOME-026 removes only the extra compound one-live-duty fence. Eligible
ordinary policy-free duties keep their actual caller limit, complete ordered
sameState and newest-first settlement. Existing typed certificate, result shapes,
caller/helper profiles, policy/pending exclusions and actual producer/finalizer
origins remain. The two exact old owner-count refusals are adopted additively;
other negatives and all frozen histories remain. No Model, IR, lowerer, grammar,
ABI or provider/effect changes. Twelve histories over three distinct shape/depth
actors are not a full crossproduct; final LIFO traces alone do not show timing.

Implementation/tools46208c656d8fc77ebbd54a2dfaa309392b116015 builds all five tools with exit0 in88.111s. Eighteen focused methods pass (10.790 unittest seconds), including three exact actor/API/Core controls, two historical positive adoptions with unchanged original JSON/code bytes, raw/mapping/policy/helper fences and explicit global-bound/LIFO/copy/double-close neighbors. Main208 commands all exit0 in154.390s:48 Reference/96 native observations over12 frozen record2/Result3/named4 full-live/innermost-settled normal/trap histories,24 maps and actual producer/model nominal/formal masks. Complete scores, raw sentinels, LIFO events, finalizations and no live files match; Source/maps/distinct scores establish route, final event order alone does not prove join timing. This finite cohort is not a shape/depth crossproduct or direct internal-vector/padding observation. All24 owned ELFs retire,606208 allocated/527296 logical bytes recovered. Separate five-command record2 trap smoke passes one reused history and retires24576 allocated bytes. Old22 expected baseline statuses passed before Check-only change; no Model/IR/lowerer/ABI/global owner-limit/policy widening. Prior3016 full at84a/tools474 predates this extension, and no new full/archive/browser/performance/theorem claim follows.
See [qualification](../../surface/tests/resources/ordered-compound-sites/QUALIFIED.md) for exact pins and pending checks.

## Draft 296 / contract 308 - copyable outcomes at ordinary resource sites

S-OUTCOME-025 extends the S024 exact typed-site certificate to Result/named
copyable outcome results with scalar/validated-record fields. The one ordinary
policy-free local-owner bound, scalar scrutinee/caller/helper profile, complete
sameState and actual producer/nominal/finalizer authority remain unchanged.
Existing full-vector guards and cleanup are reused; nested/owning/pending/scoped/
multiple-owner profiles remain excluded. The old S023 keep-scope refusal stays
negative without adoption. No grammar, Core IR, ABI or provider/effect changes.
Scalar wrapper observations do not expose internal tag/padding vectors.

Implementation/tools474f4763efe7c404e46836884e429f6ead72893e builds all five tools with exit0 in128.041s. At6b232e1b4,15 focused methods pass (7.358 unittest seconds), including actual controls/candidates/Core, raw ownership/mapping refusals, two-owner refusal and retained S023 keep/S024 fences. Main140 commands all exit0 in92.868s:32 Reference/64 native observations over eight frozen Result/named histories,16 actual maps and exact native/modeled provider nominal/formal masks. Every native tuple observes one real A open/close, finalizations[1,0,0,0], no live files and intact trap sentinels. Internal three-word/padding values remain manual expectations, not observed by scalar wrappers. All16 owned ELFs retire, recovering360448 allocated bytes (306480 logical bytes). Baseline15 expected statuses and raw authority controls passed before permission. No original packet or historical negative actor changed. Previous2995 full retains earlier pins; new full/archive/browser/performance/native-theorem claims remain absent.
See [qualification](../../surface/tests/resources/outcome-match-sites/QUALIFIED.md) for exact receipts and pending work.

## Draft 295 / contract 307 - intrinsic Bool numeric predicates

S-INFER-007 permits numeric template results fixed to unshadowed intrinsic Bool
across private/public Source and required package profiles. Numeric instance
requests remain separate from expression results; Bool context never selects T.
S022 may read fixed result metadata without requesting instances, while ordinary
checking still resolves T and checks all arms/bodies. Binder Bool priority and
all existing exact keys/budgets/effect/custody/closure limits remain. Original
binder-result cohorts and the old named artifact result refusal remain frozen;
only the explicit adoption changes admission. Package/query schemas, Core IR,
word-wrapper ABI, cache identity and native generic authority are unchanged.

Implementation/tools cdb6dd31765b87234902f8c56deaf4ed7501f5e0 builds all five tools with exit0 in123.890s. At source1d057dace,34 focused methods pass (20.835 unittest seconds). The main source-absent artifact and explicit/public/private Source gate passes79 commands in43.331s:56 Reference/112 native observations over eight frozen manual histories, both Source call modes, exact APIs/signatures/private relay inference, nominal instance keys, raw false-value/refusal output guards and actual headers. All18 owned native outputs/caches retire (303104 allocated bytes). Additive direct logical Bool wrappers at53d80526f pass14 commands with3 Reference/6native observations over three reused histories, no new independent cases or ABI. Existing monomorphic logical Bool already uses guarded word transport; original contrary packet forecast is corrected additively. Strengthened final5 methods at51d6c07ad pass (4.550s), including exact inference/type diagnostics, invalid unselected match arm and direct Bool Source-absent wrappers. First baseline refusal-status guess and malformed match/map fixture failures retain original receipts and corrected actors; all original26 packet bytes remain unchanged. Previousfull2995 keeps its earlier pins; no new full/archive/browser/performance claim.
See [qualification](../../surface/tests/inference/numeric-predicates/QUALIFIED.md) for exact pins and pending checks.

## Draft 294 / contract 306 - intrinsic Bool package auxiliaries

S-INFER-006 admits fixed intrinsic Bool value parameters beside numeric binder
parameters in required self-contained package definitions. Result remains T,
lexical binder Bool still shadows intrinsic Bool, and existing exact auxiliary
checking/instance identity/budgets are reused. Original all-T receipts remain;
only the named Bool actor is adopted additively. Other fixed types, closures,
effects, access modes and non-binder results stay excluded. Both references and
one profile row advance together. Payload schema, Core IR, ABI, cache identity,
native generic authority and theorem boundaries do not change.

Implementation/tools ca22571b12e841b85606201354fb71b77e2284c1 builds all five tools with exit 0 in 36.884s; 31 focused methods pass with exit 0 in 22.787 unittest seconds. The source-absent package and existing explicit/Source-scheme controls pass all 159 commands in 46.891s: 30 Reference and 60 native observations over the same six frozen manual histories. No-summaries zero-demand packing retains required definitions without concrete objects. Actual emitted two-input headers, raw guard sentinel/canaries, exact Count/Byte/private domains and unchanged two/one private instance sets before/after runtime pass. All 34 owned native outputs and caches retire, recovering 557056 allocated bytes. A separate three-command header/cache probe passes and is retired separately. Previous full2995 retains earlier pins; no new full/archive/browser/performance claim. An additive four-method check exits 0 in 4.283s, including a source-absent scheme whose numeric binder is named Bool: numeric actuals pass and an intrinsic Bool actual refuses S_TYPE. That receiver and the reproducible runtime driver are saved at 1bdebe3d7.
See [qualification](../../surface/tests/inference/package-bool-auxiliaries/QUALIFIED.md) for exact checks and pending work.

## Draft 293 / contract 305 - checked package callable signatures

S-TOOL-002 adds a compact signature query after normal source-package/artifact
admission. Every logical API is decoded and canonical origins checked before
root-package public logical projection. Required definitions remain required;
private finalizers, physical-only exports and native symbols gain no visibility.
The existing report schema carries binder/mode/result/origin/call hints and adds
only nonempty checked effects, preserving pure reports and caller obligations.
Canonical API empty-vs-omitted annotations remain distinct. The shared Document
index moves to a neutral Surface module without API or claimed speed changes.
Core IR, ABI, ownership, native generic authority and cache identity are unchanged.

Initial query/Document implementation b6bcbfb83 builds all five tools with exit0 (42.988 seconds) and12 focused methods pass (11.782 unittest seconds). Final checked-effects implementation/tools aadaf9e6d builds all five with exit0 (11.139 seconds);46 focused query/effects/Unicode/editor/package methods pass (12.457 seconds). At316526cc7/tools aada, all5 strengthened package-signature methods pass (4.737 seconds): exact pure/effects reports, private/malformed/Core-only refusals, Source declared/private inferred bounds, canonical omitted/empty API distinction, source/root-artifact parity after source removal, same-cache effect-header change, invalid required artifact body refusing selected ordinary lookup, and exact restore. No expected output was regenerated. Merge77c013eb3 preserves Jeff FFmpeg518bea048; no compiler/runtime/package infrastructure changes arrive. Its3-command Source/pack/source-absent-artifact smoke passes using unchanged aada tools. The completed2995-test full atd345/tools81b predates this extension; no repeat full/archive/browser campaign or performance/token/native theorem is claimed.
See [qualification](../../surface/tests/queries/package-signatures/QUALIFIED.md) for exact scope and receipts.

## Draft 292 / contract 304 - required package numeric definitions

S-INFER-005 transports only self-contained pure all-T public definitions in the
required logical interface. Canonical declaring origin and authored bytes survive
no-summary packing and are revalidated by the normal parser/preflight. Existing
scheme-free APIs retain their shape; multiple definitions and ordinary members
can coexist. Consumers demand exact checked instances with consumer-specific
physical names in actual local units. Existing logical module dependencies cover
body freshness; no new cache algorithm or generic native entry is introduced.
Only this profile adopts the old public-package exclusion. Private/Source-only
schemes, broader closures, Core instructions, ABI and authority remain unchanged.

Initial implementation e4bcf8e70 builds all five tools with exit 0 (82.704 seconds). Follow-up 9cc559a70 removes the unnecessary nonempty-input cap and rebuilds all five tools with exit 0 (25.131 seconds). At tools/source 9cc, 21 focused methods pass (6.853 unittest seconds); two subsequent exact-nominal/private-authority and codec methods pass at e1868189a (3.402 seconds). Main runtime at 518c7d641/tools9cc passes 115 expected commands (114 zero and one required native-generic export refusal), 22 package Reference / 44 native observations over eight frozen histories. Producer and consumer sources are absent for their artifact stages; no-summaries zero-demand producer has zero objects, jointly linked client archives return260, and the same consumer caches follow max/min/exact archive restoration. Actual headers, raw sentinel and canaries agree. A separate zero-argument case passes seven commands, one Reference and two native observations. The earlier raw project-context and unit toolchain-API setup failures remain preserved with corrections; original packet values are unchanged. All 34 main native outputs, four zero-case outputs, two header-probe libraries and owned caches are retired (655360 allocated native bytes). No fresh full/archive yet; previous 2981 full keeps its earlier pins. No token, performance, size or native theorem claim.
See [qualification](../../surface/tests/inference/package-numeric-schemes/QUALIFIED.md) for actual pins and pending results.

## Draft 291 / contract 303 - private scalar return contracts

S-INFER-004 permits ordinary private monomorphic scalar result omission with
scalar value parameters and no authored effects. Calls and returns share one
watched signature cell before normal checking. Exact nominal identity, conflicts,
acyclicity and no numeric default remain; public/provider/generic/non-scalar
contracts remain explicit. Existing explicit interface inheritance is preserved.
Already discovered ground helper results can serve S022 lookup without scanning
helper bodies. Same-cache body edits must refresh private/dependent signatures
while the public API remains stable. Broader S0 omitted-result/unit rules are
separate. Both references advance together; Core instructions, ABI, ownership,
templates and native trust boundaries do not change.

Implementation/tools acf336315 builds all five tools with exit 0 (130.090 seconds). All 54 inference-focused methods pass at 5cf2ecc69 (7.190 unittest seconds); 15 resource/record methods pass at dfdfc4f65 (13.647 seconds). Runtime at dfdfc4f65 / tools acf336315 passes all 270 commands, 48 Reference / 96 native observations over the same six manual main contexts, plus four package runs qualifying the route and original/edit/restore on one cache (two distinct states). Exact private types, selected APIs, checked Core, raw trap sentinel and canaries agree. All 48 native outputs and owned package cache are retired. Original diagnostic/setup/receiver failures are preserved with additive explanations; frozen controls/values remain unchanged. Previous 2,981-test full retains earlier pins; new full/archive deferred to stable batch. No compiler-speed, binary-size or whole-agent token gain is claimed.
See [qualification](../../surface/tests/inference/private-scalar-returns/QUALIFIED.md) for actual receipts and pending work.

## Draft 290 / contract 302 - records at certified ordinary resource sites

S024 separates structural copyable-record shape from mandatory checked-site
permission. At most one ordinary policy-free local owner may remain; scalar
caller/scrutinee/helper boundaries and default template purity stay unchanged.
Every typed node/projected base, exact ordered custody and producer/finalizer
origins remain checked. Existing complete record joins and cleanup are reused.
Scoped/multiple record and resource-graph outcome joins stay excluded; global
scalar owner/policy admission, Core IR, ABI, grants and theorems are unchanged.

Both references and all scalar/record/outcome mirrors retain prior cohorts and
stable IDs. The old-gate baseline, all-five build, corrected 15-method targeted run and all 72 integration commands pass at their exact pins. The four frozen contexts have 16 Reference / 32 native observations and eight maps; actual cleanup and all eight ELF retirements pass. Original fixture/environment setup failures remain preserved. Full/archive refresh is deferred.
See [qualification](../../surface/tests/resources/record-match-sites/QUALIFIED.md) for exact pins and separate
control/runtime observations; the earlier2,981-method full predates this change.

## Draft 289 / contract 301 — closed copyable outcome match values

S-OUTCOME-023 adds exact tagged Result/named-outcome results to the resource-free
word-vector match join. Every alternative field retains the existing scalar or
validated-record gate; no nested outcome payload, owner carrier or graph/profile
permission is added. A shared result predicate aligns elaboration, Aggregate and
Body guarding. Full vacant vectors, exact widths, snapshots and recursive active-
field guards with independent zero padding retain the existing semantics.

S022 exact-anchor behavior is unchanged; bare tags cannot select a result type.
Existing provider-free flat outcome producer ABI remains authoritative, as do
actual unsupported native gates. Scalar totals alone do not validate padding;
full producer words are a separate observation. No parser/Core instruction,
owner ABI, grant, theorem or performance claim is added.

Both references, VC-003/007 and all scalar/record/inference/development mirrors
retain earlier cohorts. Only the named old copyable-Result-result refusals are
adopted, preserving original JSON and the first canonical-API expectation error.
The corrected baseline, all-five build, 164 focused methods and corrected raw checks pass at their exact pins. The 92-command runtime passes 32 Reference / 64 native pointer observations, 16 maps and all 16 owned ELF retirements over eight manual histories. Full regression passes 2,981 methods with zero failures, errors or skips. Generated value-root behavior remains unrun.
See [qualification](../../surface/tests/outcome-match-value/QUALIFIED.md) for exact source/tool pins,
pre-change versus post-change outcomes, and the unrun value-root boundary.

## Draft 288 / contract 300 — exact match result inference

S-OUTCOME-022 derives an ungrounded match-result context from unique exact typed
arm-root evidence: actual local/payload types, explicit closed record/domain
constructors, non-template helper result signatures or intrinsic Bool. Numeric
literals do not choose a nominal domain. Structural payload shadowing, exact
conflicts, absence, nested context and arm-order behavior remain explicit.

The known-context path is unchanged. Inferred checking uses one scrutinee check,
one bounded anchor scan and one ordinary full arm pass; no recursive speculation,
generic request, later-use default or global fixed point. Existing result shape,
layout, static/purity/custody, resource and native ABI gates stay authoritative.
No parser, lowering/Core instruction, grant or theorem change follows.

Both references, VC-002/003 and all scalar/record/development mirrors preserve
S016/S021 cohorts. Only the old record missing-result-context row is adopted;
old scalar unanchored-literals still refuses. Twelve record histories are reused
byte-identically; seven new probe pairs retain fourteen separate scalar inputs.
The corrected baseline, all-five build, 136 focused methods and unchecked controls pass at their exact pins. The runtime passes 514 expected commands, 104 Reference / 208 native observations and 52 maps over 26 contextual histories; all 80 owned ELFs are retired.
See [qualification](../../surface/tests/match-result-inference/QUALIFIED.md) for exact pins, outcomes and
preparation corrections; no new performance or whole-agent gain is claimed.

## Draft 287 / contract 299 — closed record match values

S-OUTCOME-021 extends ordinary resource-free match expressions to an already-known
exact copyable record result and scalar/record outcome payloads. Positive checked
word width1..256 and no physical owner carrier are mandatory. Full fresh vectors,
exact arity checks and recursive selected-record guards precede complete lane
assignment. Existing scopes, selected evaluation, scalar bounds, nominality,
cleanup snapshots and resource-graph scalar certificates remain.

Outcome-valued results remain deferred. No parser/Core instruction, owning join,
ABI, grant or theorem changes. Existing provider-free flat record ABI admission
and provider-bound/unsupported compound S_ENTRY gates are preserved. The frozen
packet's broad Source-only statement is corrected additively, with its first
focused failure retained. API-SELECTION similarly preserves the two original
API-scope failures and unchanged public contracts/behavior literals.

Both references, VC-003/007 and all scalar/development/resource-boundary mirrors
record the change. Actual Core, 132 focused tests, full regression and 48 Reference / 96 native observations qualify the selected closed-record profile at their recorded pins. Exact effect traces, trap sentinel, snapshots and 24 maps match; existing ABI gates remain.
See the [qualification](../../surface/tests/record-match-value/QUALIFIED.md) for exact source/tool pins,
actual outcomes and retained corrections; no new performance or whole-agent
claim is made by this editorial pair.

## Draft 286 / contract 298 — pure scalar sites with checked failure policies

S-OUTCOME-020 permits already-admitted keep/replace duties at existing exact
pure scalar sites, removing only the policy-absence predicate. Complete ordered
state includes policy identity; existing enclosing failure-profile admission and
all remaining duty/caller/subtree conditions stay authoritative. The common
emitter already restores full cleanup state. Ordinary guarded Err settlement
remains distinct from already-trapped raw cleanup; no policy conversion/inference,
new profile limit, Core instruction, emitter, ABI, grant or theorem is added.

Both references and VC-003/004/development mirrors preserve S018/S019 cohorts
and pins. Only the old scoped-live-policy row is newly adopted, with prior
ordinary two-live and count-four adoptions kept separate. The twelve-case packet
uses unchanged input-only model and physical file observer/headers.

The frozen packet at `40490188b` passes all 16 expected pre-change statuses. Compiler/tools `fd1922a73` passes the all-five build; 129 focused/profile tests and unchecked controls exit 0 at `ddf03372e`. Runtime source `4adfe177f` / tools `fd1922a73` exits 0 with 242 expected commands: 241 successes and one required missing-grant refusal. Across twelve frozen contexts, both treatments and call modes yield 48 Reference / 96 native observations at O0/O2, with 40 checked source maps. Complete values, raw trap sentinels, actual file-finalization order/counts and live flags match. All eight owned ELFs are retired and absent. Receiver preparation/source-map corrections remain separate from compiler behavior; frozen expectations and provider bytes are unchanged. See the qualification guide for exact pins and original receipts.

The earlier 2,964-method full at source `f456bc5b3` / tools `99d3ae6a1` predates this successor and retains its original scope. No fresh full pass is claimed here.
No broader phase, cancellation, native proof, speed/size/token or whole-agent
claim follows. Jeff's reserved preceding edition is retained when present;
this generator always increments its actual reviewed base by exactly one.

## Draft 285 / contract 297 — file calls and shared readers

Physical and indented procedures resolve public names through their defining
file’s imports. For a sibling-supplied provider, add a file import or declare
`import proc NAME` at the use site. The AAC fixed and floating implementations
exercise explicit selection. Package name resolution retains its explicit
bindings. S-FRAME-001 includes indented files in the documented check and
signature commands. A shared-reference formal can borrow a place at a call.
Collection readers use this facility while an existing shared loan is live.
The new call representation retains both continuations through lowering.
The preceding ordinary-duty-list rule applies to scalar match expressions.

## Draft 284 / contract 296 — pure scalar sites over ordinary duty lists

S-OUTCOME-019 removes only the scalar match's extra zero/one count fence.
Every already-admitted duty must satisfy the unchanged ordinary local finalizable
predicate, and the complete ordered state stays exact across scrutinee and every
arm. S018 purity, caller boundaries, cleanup snapshots and all exclusions remain.
Ordinary owner limit of four and actual existing profiles, including the prior count-four
adoption, are unchanged. No Core instruction, emitter, owner ABI or grant changes.
Both references, VC-003/004 and predecessor/development mirrors preserve the
original S018 cohort/pins and publication-only native boundary.

The eight-file packet at `11702a171` passes its 16-status old-tools baseline. Implementation/tools `7cc997c4c` passes the all-five build and explicit unchecked/mapping-only rejection. The corrected 94-method focused run at `20445bb86` exits 0 after recognizing the earlier count-four adoption; its original failed expectation remains preserved. At source `e51c7eb42` / tools `7cc997c4c`, the runtime exits 0 with 132 commands: 131 admissions/executions and one required missing-foreign-grant refusal. Across the same eight contextual histories, both treatments and call modes produce 32 Reference and 64 native observations at O0/O2. Complete frozen values, trap raw sentinels, ordered close events, finalization counts and live arrays agree. All eight owned ELFs are retired and absent. Two earlier receiver failures remain separate: a module-wide API query against a selected-entry literal, then duplicate private generated variants when importing independently emitted modules together. Receiver-only fixes query each exact entry and export each independently admitted module without rewriting generated code or output oracles. The earlier 2964-method full pass at source `f456bc5b3` / tools `99d3ae6a1` predates this feature, lazy header collection and the later Core integration; it is not a fresh full pass for ordinary duty-list matches.
Eight independent contextual histories and an unchanged physical file observer
are frozen, but observer availability alone is not native qualification. No
unbounded resource, native theorem, speed/size/token or whole-agent claim follows.

## Draft 283 / contract 295 — local private word-call graphs

S-FRAME-001 extends private word-input equality inference to local acyclic direct
private call components. Typed intermediate headers participate as exact anchors,
even without physical roots. Direct formal cells connect through existing parsed
parenthesized statement calls; explicit headers/defaults and typed physical
places ground them. Missing cells, exact conflicts, ambiguity and cycles refuse.
New private edges remain word-only across all participating formals. No-hole
files and unrelated valid typed generic/inline/signature declarations retain the
ordinary path. Original call-free evidence and independent EBML recipes remain.

The same source-preserving overlay feeds both cached headers. Normal call mode,
readonly, result and exit checks remain authoritative. Both references, VC-002
and its development mirror describe the extension; four finite conformance
fixtures cover admission, no anchor, conflict and cycle. No Core IR/ABI, default,
effect, resource/owner, generic, imported or foreign inference is added.
Adjacency queues are linear after candidate discovery, with source-sized bounds;
this is not a measured compile-speed or formal name-resolution result.

The packet frozen at `ecefa8fe3` meets eight expected baseline statuses using tools `68d06c8a2`. At implementation/tools `99d3ae6a1`, all five tools build with exit 0 in 75.679958 seconds, and 91 focused methods exit 0 in 11.970 unittest seconds. Each explicit, defaulted and inferred lane passes six commands, 24 Reference and 48 native observations over the same eight input recipes, with O0/O2 and retired executables. At each optimization level, the complete ELFs are byte-identical across the three lanes. Eleven cache steps match seven admissions and four intended refusals; logical-call, frame/generic/loan and package integrations also exit 0. Lazy collection at `35157a9c4` separately passes its build, 91 focused methods and the same runtime/cache/integration matrix. The merged Core update at `9289fd876` separately passes its build, 91 focused methods, that matrix and the native-link parser/consumer checks. Repeated phases and accessors are not additional independent input histories. Native accessors expose helper refusal through a status word with full partial-write values; this is not a direct native helper-refusal ABI qualification. The qualification guide retains original setup, incomplete-budget and preparation failures separately. A completed full at source `f456bc5b3` / tools `99d3ae6a1` passes 2,964 methods with zero failures, errors or skips: actual test and supervisor exits 0, 659.158 unittest / 664.603387 supervised seconds, and 8,892 durable start/success/stop events. This run precedes lazy collection `35157a9c4` and Core merge `9289fd876`; no fresh full at either followup is claimed. Original failed and incomplete attempts remain unchanged.
No new native proof, whole-agent/token, speed or deployment-size gain is claimed.

## Draft 282 / contract 294 — pure scalar sites with unchanged duties

S-OUTCOME-018 supplies one exact typed expression-site certificate for empty
helpers and ordinary resource-producing callers. It replaces the function-only
eligibility machinery of S-OUTCOME-017 while preserving that cohort and pins.
All subtree nodes/arms/nested matches and actual pure Source callee closures
check; unrelated caller resource operations are not expression purity roots.
Caller contracts remain value-only scalar/Result without owners.

Zero or one ordinary local finalizable duty stays ordered-exactly unchanged
across scrutinee and every arm. Nonempty scoped/retained/pending/temporary/
product/envelope or multiple states remain excluded. The common emitter compares
and restores three cleanup fields plus conservative bounds, preserving generated
instructions and fresh/refusal state. Post-settlement traps cannot reuse stale
cleanup. Both references, VC-003/VC-004, development and predecessor mirrors
record the successor and two explicit historical refusal adoptions.

Core calls/guards/dispatch suffice; no Core instruction, owner ABI, provider
grant or theorem changes. Two full provider-dependent Source examples retain
the live-owner and after-settlement contexts without inventing lifecycle traces.

The first build at `c28579b95` exits 1 in 20.925957 seconds on Lean record-update layout; that original receipt remains. The formatting-only correction/tools `1c4b5de7b` builds all five tools with exit 0 in 84.188957 seconds. At source `5d6f0ef61` with these tools, 84 focused methods exit 0 (9.317 unittest / 9.496155 supervised seconds); the explicit unchecked/mapping-only Lean check exits 0 in 0.919890 seconds. At runtime source `ced3c9b11` with the same tools and frozen packet `79c769a22`, all 91 commands exit 0, with 16 Reference observations (8 true / 8 false), 32 native observations (16 true / 16 false), 8 treatment/context/call-mode cells and 16 owned executables retired and absent (250880 logical / 262144 allocated bytes). The same two literal input recipes are exercised in two Source cleanup contexts: four contextual cases, not four unrelated input discoveries. Both call modes and O0/O2 are covered. The earlier completed 2946-test full regression remains at source `5b8a7974d` / tools `e0d146031`; it is not a fresh full pass after this change or the later Core integration.
No physical finalizer count/order, broader resource join, native theorem,
binary/compile/runtime performance or whole-agent efficiency is established.

## Draft 281 / contract 293 — calls across modules and borrowed C records

A framed call reads its parameter modes and ordered results from the declaration
visible at the call site. Imported procedures and public C bindings use that
contract. Package interfaces carry the logical signature with the physical
frame. Rebuild compiled package images to record the parameter modes and both
result lists. A call to a transitive public procedure now checks its declared
modes. Supply `edit dst` for an edited argument or use `..` to forward it
by name. `./dev signature` exposes the declaration and call forms. A
propagated refusal can run a lexical sequence of checked cleanup statements.
An inline `if` can transfer directly to a loop or a label.
[Framed procedures](../../surface/spec/SPEC.md#physical-frame-procedures)

The C exporter can map an immutable host schema to members of an application
record. Clang determines the member layout. The host must supply initialized
storage with valid extents throughout the borrow. The mapping declares which
foreign calls preserve those projections. Export groups can describe their
public declarations, providers, dependencies and reachable workers.
[Host contract](../../core/spec/SPEC.md#vc-013)

Byte planes and cursors describe checked rows and advancing reads. A failed
publication returns the unfinished object to the caller for recovery or
disposal. A numeric region can specify iteration order for a recurrence and
explicit conversions for mixed inputs. Region planning tracks descriptor
stability and payload effects. Grouping stores must preserve the written
prefix on refusal. [Storage](../../core/spec/SPEC.md#vc-005) ·
[Optimization](../../core/spec/SPEC.md#vc-016)

## Draft 280 / contract 292 — duty-free scalar helper composition

S-OUTCOME-017 is an explicit successor scope for S-OUTCOME-016 resource-graph
composition. It requires whole pure scalar helper/callee certification and a
checked empty-duty walk across scrutinee and each separately scoped arm.
Representation-map presence is not local custody authority; resource-empty
mapping environments reject. Owning callers retain their ordinary call/refusal
cleanup boundary. Direct live-duty matches and arbitrary empty sites in owner-
producing functions remain excluded. Typed generated instances receive the walk.

Both references, VC-003/VC-004 and development/match mirrors preserve exact Source
nominals, actual producer/finalizer mappings and existing owner ABI. No emitter
owner-state join, Core instruction, frame syntax, grant or theorem change is
required. Exact additive records preserve the historical combined graph refusal
and both invalid provider attempts before the admitted correction.

At implementation/tools `8f85ea5ea`, the all-five build exits 0 in 78.670562 seconds and the explicit unchecked/mapping-only Lean check exits 0 in 0.969260 seconds. Two original 63-method focused attempts fail at provider control admission: first the input formal, then a missing refusal word. The exact additive correction at `a212f2181` uses the actual `x` formal and `Result[Tiny,Tiny]` singleton refusal contract; corrected 63 methods exit 0 (2.350 unittest / 2.473971 supervised seconds). At runtime source `a1211442e` with these tools and frozen packet `444a77a2c`, all 47 commands exit 0, with 8 Reference and 16 native observations over two independent success/trap histories, both call modes and O0/O2. Eight owned executables retire 125536 logical / 131072 allocated bytes. Separate Source/API and actual Core composition at `4f604408c` with the same tools passes one method (exit 0 / 0.232 unittest seconds): a scalar_join[T] closes one exact Tiny instance from the result context inside the owning caller, and both emitted Core call modes admit. This is no additional Reference/native generic-runtime qualification. The completed 2946-test full regression remains at earlier source `5b8a7974d` / tools `e0d146031`; it is not a fresh full-suite pass after this resource-composition change.
Finite publication/held0 observations establish no C finalizer event count/order,
general custody-neutral expression join or performance/whole-agent gain.

## Draft 279 / contract 291 — pure Result computations in numeric templates


S-INFER-003 and S-OUTCOME-016 admit known-context scalar match values inside
numeric template bodies. Internal expression types and ordinary helper returns
may be Result of two scalar payload contracts. Helper parameters and template
signature contracts remain scalar, with the exact numeric binder result. Named
sums/records, nested or owning Result payloads, outcome helper parameters and
external/effectful/framed/host/view/task bodies remain excluded.

This is a deliberately bounded purity-profile extension, not removal of a
syntax fence alone. Visit all arms for calls, lexical scopes and cloned syntax;
charge arms/payload bindings and retain exact per-instance nominal/constant/tag/
arity checks, existing budgets and full transitive pure-callee closure. Public
zero-instance preflight retains dependent typing as deferred. No old fixture or
qualification is relabeled; the original private/public/match studies keep their
pins. Both references, all numeric-template mirrors and match-value mirrors
record the explicit successor scope. Core dispatch, calls, guards and joins
suffice; no instruction, frame grammar, representation, ABI, provider grant,
generic native entry or theorem changes.

At implementation/tools `e0d146031`, the all-five build exits 0 in 48.872473 seconds and 56 focused methods exit 0 (4.158 unittest seconds). At runtime source `5b8a7974d` with the same tools and frozen packet `4fb0b92e7`, all 108 commands exit 0, with 28 Reference and 56 native observations across seven independent histories, both call modes and O0/O2. Sixteen owned executables are retired. Four histories select values; three invalid-input histories qualify existing export guards, not selected-body arithmetic traps. Public zero-instance admission and negative preflight cases are Source checks, not runtime generic proof. A separate fresh full at `5b8a7974d` with compiled `e0d146031` passes 2,946 methods with zero failures/errors/skips: actual test and supervisor exits 0, 368.463 unittest seconds / 371.337999 supervisor seconds. Its per-test ledger is retained. This does not establish the cause of the historical incomplete run under #459, whose original receipt remains unchanged.
Qualification remains finite; no resource-duty join, generic all-types proof,
binary/compile/runtime performance or whole-agent efficiency claim follows.

## Draft 278 / contract 290 — known-context scalar match values

S-OUTCOME-016 adds an expression node with exact already determined scalar
result context and copyable scalar-payload outcome. All arms retain exact nominal,
static-constant, payload-scope, call/effect, budget and source-origin checks.
A fresh vacant scalar place is written only after the selected arm succeeds;
no zero/default is fabricated and branch bounds are conservatively joined.

Core dispatch, guards, moves and jumps are sufficient; its IR, frame grammar,
ABI, grants and theorem boundary remain compatible. Both references and the
VC-003/development mirrors distinguish this expression profile from terminal
S-OUTCOME-015 and ordinary S-OUTCOME-014. Resource/owner/private-carrier,
host/view/text, task, numeric-template and frame contexts remain excluded.
Historical returned-match refusals are preserved, with explicit additive
adoption for the newly available scalar expression context and a now-semantic
missing-return refusal. No old qualification is relabeled as a new pass.

At implementation/tools `e3bd3309b`, the all-five build and 72 focused methods pass. Numeric runtime at `569221f64` passes 76 commands, 24 Reference and 48 native observations over six histories. Separate scalar-effect runtime at `c6dbc3a2d` meets all 71 expected statuses (70 success, one missing-grant refusal), with 16 Reference publications and 32 native trace observations over four histories. Both call modes and O0/O2 pass; all 16 owned executables are retired. The scalar-match qualification guide records exact pins and limits. Six numeric histories do not qualify Bool runtime,
universal effect ordering, resource custody, general native refinement, performance or
whole-agent gains. The incomplete full regression #459 remains separate.

## Draft 277 / contract 289 — explicit returned match statements

S-OUTCOME-015 shares an explicit outer return marker across expression arms and
normalizes directly to existing match/return statements. Each expression arm and
the closing match require semicolons. Distinct authored-arrow sites preserve
per-statement custody identities while outer return/match and expression origins
remain available. Logical arm scope/depth and ordinary exact return, effect,
exhaustiveness, guard, cleanup and publication checks remain.

This is no Expr.match, binding/argument match, implicit general return or new
owning-return profile. Existing S-OUTCOME-014 block/explicit-return arms and its
bare-expression refusals remain. Both references, canonical Surface grammar and
VC-003/profile mirrors record the bounded frontend form. Core instructions,
frame syntax, representation, ABI, grants and theorem boundaries are unchanged.
At b87, all-five build exit0/163.294033s and65focused methods exit0/1.960s. At3672021ab/toolsb87,76commands exit0/24Reference48native observations cover six frozen histories;8ELFs retire131072allocatedbytes. First748d build failure remains. No new full; incomplete regression459 stays open. [Qualification](../../surface/tests/returned-match/QUALIFIED.md).

## Draft 276 / contract 288 — public Source numeric schemes

S-INFER-003 separately admits canonical public Source schemes with explicit
NumericDomain relationships and closed auxiliaries. Unused public dependent
body typing is explicitly deferred after lexical/name/type/call/purity/cycle
preflight; unused private refusal and all demanded exact body checks remain.
API schemes and authored context are separate from concrete functions. Header
fingerprints do not authorize stale Source/dependency bodies. No generic native
entry, public compiled-package/archive scheme transport, Core IR/ABI or proof
change follows. Private histories remain unchanged. The reviewed guide records75focused methods,
216runtime commands and2Source editor methods with their distinct pins. A later
full attempt timed out without completion; #459 and the original receipt remain
open rather than being reported as a passing full.

## Draft 275 / contract 287 — closed scalar numeric-template parameters

S-INFER-003 admits explicit value parameters typed by T or closed Bool/numeric
domains, keeping the result exactly T. Fresh per-call T cells cover only binder
positions/result; closed positions keep their own exact contracts in ordinary
constraints and private input discovery. Unknown/nonscalar contracts retain
S_TYPE/S_UNSUPPORTED. Existing zero-argument/result-only, monomorphic, purity,
instance-key, graph and budget policies remain unchanged.

Both references and four manifest mirrors record this Source admission extension.
Core instructions, ABI, grants and theorem boundaries do not change. The
[independent auxiliary packet](../../surface/tests/inference/private-numeric-generics/auxiliary/CONTRACT.md)
and [auxiliary guide](../../surface/tests/inference/private-numeric-generics/auxiliary/QUALIFIED.md) retain separate qualification; prior arithmetic/
effect results keep their original pins. No new evidence counts are supplied here.

## Draft 274 / contract 286 — checked unsigned floating conversions

VC-013 documents checked binary32/64 trunc_u32 alongside trunc_u64 and signed
32-bit exponent transport for ldexp/scalbn. Invalid conversions refuse before
native conversion; successful native flags remain target behavior. Checked region
loops retain geometry preflight and original-worker fallback. Linux/system-CC
conversion and grouped-exponent checks at 2512 both exit 0; existing stdlib and
RV64D receipts remain separate. No new RV32/RV64 execution, native theorem,
Surface floating family, Core instruction or public ABI is claimed. D273 integer
rounding and all earlier histories remain unchanged.

## Draft 273 / contract 285 — typed native integer rounding

VC-013 records integer-valued lrint/llrint expressions and direct native calls.
C long and long long retain target-dependent ranges and native library behavior;
checked truncation remains separate. Public word transport, module grants and
Surface scalar-0 numeric families remain unchanged. Linux/GCC qualification is
recorded separately from peer platform reports and the earlier full-suite run.
This edition independently documents reviewed b824 source because the peer
attachment was unavailable; it does not import or claim the peer patch/checks.

## Draft 272 / contract 284 — bounded private numeric templates

S-INFER-003 selects explicit private `[T]` numeric-domain schemes with fresh
per-call inference and exact closed nominal instances. Every demanded body and
pure scalar call closure is checked; unused/unknown/conflicting types refuse.
Unmarked private inference stays monomorphic. Explicit ordinary callee headers,
original acyclic/depth12 graph and 16/template, 64/graph, 16384 cloned-node, 4096-request
budgets apply. Existing Core lowering/word ABI/grants/proofs stay unchanged.
Inspection records origins; context retains one authored body. Original template
entry/edit and package/cache freshness remain separate gates.

Original forecasts, raw scalar Core-control S_LIBRARY refusal and additive Result
control correction remain; phase A build exit 0/seven focused exit 0 covers parsing/failclosed
only. First 2cc build exit 0/285.035348s and focused 17 fixture failure are preserved;
corrected b427 build exit 0/69.056237s,60 focused exit 0 and two plus four budget methods exit 0 follow.
First runtime stops after five child exit-0 commands before Reference/native on an
incorrect full-module API equality assumption; private Code0 stays exposed and
corrected fifteen selected-entry queries use independent projections. Runtime
9d626/tools b427 passes 297 commands exit 0/48 Reference/96 native over eight literal histories
repeated three treatments/modes/O0/O2; sixty executable ELFs retire 983040 allocated
bytes. First full 2906 at 9d626 passes with exit 0/503.850 unittest/507.850423043 supervised seconds.
Normal authored-template editor2 passes0 at 628909/tools a674: invalid 255 no
publication, valid min edit, stale old revision and exact restore; no edited-min
runtime credit. Original/generator API and original rich-context entry refusals
remain. Private package definitions reuse the ordinary Pipeline, preserving
lexical binders and public concrete boundaries; private physical worker names
are Core-safe encoded. First dcab build exit 0/focused 19 two worker-identifier errors
are retained; corrected d07 build exit 0/19 pass exit 0 follows. At e278/tools d07, package 22
commands exit 0/10 Reference observations qualify cold/warm/body-min/caller-domain/
shadow/restore in one candidate cache; source restored and two caches with 1695744
allocated bytes retired. No package native/archive/corruption/performance or new
full claim; standalone2906 stays9d626. No later-Core full, fresh SDK, native
overflow/argument-order observer, generic native entry, unique machine body,
size/speed or whole-agent ratio is claimed.

## Draft 271 / contract 283 — grouped floating results and unsigned truncation

VC-013 lets a private native expression produce several floating or predicate values
from one call. A checked caller can keep the source call boundary for related
functions such as sine and cosine. A predicate produces zero or one; a group may return it alongside a float. Existing scalar calls retain their ABI and package image.
`trunc_u64` converts the entire representable unsigned range at either floating
precision and refuses before conversion for other inputs. At the reviewed `9a38dde16` source, the M5 built all five compiler tools and
passed the scalar, grouped-result, native-region and complete package suites.
The package reader also opened an archive produced before grouped results.
The grouped differential covers 4,097 angle pairs, mixed result tuples and
72 predicate observations per compiler configuration. The conversion tests
compare words, refused outputs and exception flags in all four rounding modes.
Separate Clang 18 and GCC 13 runs on Xeon exercised the native operations.
[Grouped native results](../../core/tests/integration/ambient_groups/check.py)
· [Checked conversions](../../core/tests/integration/ambient_f32/check.py)

## Draft 270 / contract 282 — designated finalizers cannot return owners

S-OWNER-001 clarifies global terminal designation: after exact take-input and
Result validation, the complete Source result MUST be non-linear on both arms.
Source rejects at the using finalizer token even for unused resources. Explicit
owned-output operations remain legal; migrate by designating a non-owning
terminal and explicitly matching/settling the owned transfer. Supported copyable
payloads are not banned. S-OWNER-016's narrower phase terminal gate stays separate.
No recursive cleanup chain, Core IR, ABI, grant or proof change.

Old1f3b/tools3555 admit provider/all4SourceAPI; bad2 emit then Core-refuse both
modes with no native execution, while good2Core admit both. Wrongcwd Reference
failure is retained separately from corrected4commands/eight observations.
Tool40b77 build0/focused96pass0. Runtimed0de5 passes55 expected statuses
(49zero/six Source refusals2),8 Reference/16native positive observations, eight
executables retired131072 allocated bytes. Full word/sentinel/canary/prototype
checks do not imply general native correctness. Only copyable Payload5 is
qualified; record/named positive controls remain unrun. Historical S016 counter-
examples/receipts are preserved with additive active-refusal migration. The last
full2883 remains3555 pre-guard; no fresh full suite is claimed.

## Draft 269 / contract 281 — checked private ordinary phase transfers

S-OWNER-016 projects each active private provider's checked split/stored owner
transfer, preserving exact Source nominals, finalizer origins and physical edge
provenance. A complete private scalar-Result terminal map cannot produce fresh
owners or boxes; any bad member invalidates the candidate. One current duty,
empty loop entry and explicit settlement remain. Counts' multi-resource shape
preflight is eligibility only; S-OWNER-015 stays a separate fallback. No Core
representation, instruction, ABI, grant or proof changes.

Original split/other-producer forecasts remain frozen with additive Source/Core
adoptions. Original050564 build0 and focused diagnostic-priority failure remain
separate from corrected3555 build0/focused93pass0. The first runtime fails before
native on Count-bound inner arithmetic; nine probes0 and an additive explicit
Byte-operand recipe preserve original five blobs, provider, actor and oracles.
Corrected runtime197 expected statuses passes (193zero/four trust refusals1),
32Reference/64native over eight new contexts/two instances; count/unrolled both
modes/O0/O2, eight executables retired196608 allocated bytes. While Source/Core
only. First new full at corrected3555 passes2883 methods actual0 (521.924
unittest/526.092580527009 supervised seconds); no failed full precedes it.
No physical-resource, general native, performance
or whole-task claim. See [S-OWNER-016](../../surface/spec/SPEC.md#s-owner-016).

## Draft 268 / contract 280 — checked iteration-local stored transitions

S-OWNER-015 adds only direct full matches of actual checked stored providers,
consuming one original named ordinary owner and returning that same nominal first
in every private arm, plus at most one scalar. Preliminary count shape admission
is separate from typed provider authority. Arguments and selected payload guards
retain their existing cleanup timing; every ordinary edge explicitly settles.
No Core IR/ABI/grant/proof or normal-exit finalization change.

Frozen5aea baseline0/2/2, tools46f96 build0, corrected88 and197expected-status
runtime atcfee pass (32Reference/64native, eight finite contexts including real
Byte256/Code64 callbacks). Separate0833 split-provider discriminator passes89
focused methods; the later cb9 exact-producer discriminator passes90 with another
provider mapping the same Step. Unchanged old unused-sum JSON and its additive admission remain
distinct from original87failure. A receiver exact-pin preflight mistake failed
before targets. While Source/Core only; last full2874 predates this slice. No
physical-I/O, termination, performance, whole-agent or native-theorem claim.

## Draft 267 / contract 279 — bounded native floating regions

VC-013 records the new qualified route for explicit region-policy floating
arithmetic in checked worker loops. Preserve the earlier `4a131e840` scalar
fallback as history. Shape-only geometry/access preflight precedes native data
execution; declining retains the original worker and its partial-write/refusal
semantics. Ordinary expression/portable policies, public ABI, grants, Core IR
and proof boundaries are unchanged. Two Region planner/emitter paths join the
reviewed source inventory. No source migration is required.

Merged source `6bcb48a289` builds all five tools with exit 0 in 52.157192 seconds.
At fixture `5aea28fa3`, GCC region checks pass under two contraction settings,
including four rounding modes, flags, partial writes and alias refusal. GCC
ambient checks and 20 affected Surface methods pass (1.310 seconds). No
Clang-region, other-target, speed or general native-proof claim follows; D266
S-OWNER-014 runtime and full-suite evidence is not relabeled as this integration.

## Draft 266 / contract 278 — scalar named iteration outcomes

S-OWNER-014 adds only an enclosing named outcome with an actual canonical sum
entry and scalar fields in every arm. Scalar/scalar-Result behavior and all
S-OWNER-013 family/body/custody/mode/effect limits remain. Records, Result-record,
nested/owning outcomes and general copyability remain excluded. Core tag/payload
word transport, cyclic checks, ABI, grants and proof scope are unchanged.
The old Report refusal remains frozen beside separate exact-Source adoption.
Packet `60c8` retains five old actor contexts plus one new simultaneous read error 6 / close error 7 context.
Tools `bd085` build with exit 0 in 34.283 seconds; positive Source/API/Core checks
pass, but the first focused run of 79 methods exits with code 1 on two missing
record semicolons. Additive test-only correction
`d1252c2f0` preserves original recipes/diagnostics and all oracle values;
corrected 79 passes in 4.575 seconds. Runtime at `ee5bd8167` / tools `bd085b1ca`
passes 24 Reference / 48 native observations and 148 expected statuses
(144 zero/four trust refusals1), retiring eight executables (180224 allocated
bytes). While remains Source/API/Core only. First full 2874 exits with code 1
on stale R3 R01 Report refusal; test-only `d127a8aee` adds exact old Source/API
and both-Core adoption without editing JSON. Its corrected eight-method check
passes after two retained provider-setup test failures. Corrected full2874 at `d127a8aee` passes in 462.163 unittest seconds
(465.678 supervised seconds), with stable HEAD and tools `bd085`. No grammar migration, resource-phase, performance, whole-task
cost or native theorem claim.

## Draft 265 / contract 277 — iteration-local ordinary acquisition

S-OWNER-013 permits one direct checked acquisition Result full match in an
outermost loop body, for one standalone private ordinary finalized family,
scalar/scalar-Result boundaries, no incoming owner and empty loop/current duties.
Every ordinary edge explicitly settles; normal exit gains no automatic cleanup.
The exact match capability is cleared for arguments/arms; helper, header,
nested-body, named Report, using, stored/pending and imported/public profiles are
not widened. Once-only count preheaders retain their existing behavior. The
1125187 nine-context packet and separate6b035 nested refusal remain distinct;
old named-Report refusal bytes are preserved. Corrected toolsc044 build0 and
focused76 at76c910 pass0. Runtime41100bd passes308 expected statuses,54 Reference/
108native through actual cyclic Core, with exact native handles/events/counts,
Result words/sentinels and canaries; Reference observes publication/held0 only.
Nine finite contexts repeat across controls/modes. Twelve executables retired
270336allocated. Interrupted compile254, bounded probes, syntax corrections and
first test-category failure stay separate in the [verified evidence](../research/results/iteration-local-owners-linux-20261117.json).
Core instructions, representation, ABI, grants and proof scope are unchanged;
no grammar migration, runtime/performance/task-cost or native theorem claim.

### Ambient typed operands and logical header convenience

VC-013 records the additive6fe09fbf0/906670d51 Core interface: typed positional
integer/float conversions, consistent repeated input kinds and consecutive
indices; canonical signed 32-bit word transport and range refusal before conversion;
and mixed private scalar helper parameters. Raw and logical headers share
`Source.Ambient`; checked `x = add(x,y)?` notation does not change public word ABI,
input retention, origin grants or Surface resource authority. Existing homogeneous
spellings need no migration. S-OWNER-013, S-MODULE-022, region scalar fallback and
the explicitly unrun RISC-V branch remain unchanged. Earlier048d fixture evidence
does not qualify this new behavior; its finite integration receipts are separate,
with no new fullsuite/owning-native or theorem claim. Draft265/contract277 remain.

## Draft 264 / contract 276 — public-nominal returned Source calls

S-MODULE-022 extends checked Source return composition to the exact public stored
nominal, through ordinarily visible imported public or same-unit private Source
targets. One original take formal, exact resolved signatures/modes/origins,
scalar extras, scalar bind/assign prefix and existing acyclic ownership checks
remain mandatory; no leaf-ending rule is introduced. Provider S014, private S019
and formal-return S020 boundaries remain distinct. The frozen S020
public-source-call-return refusal is preserved and superseded by a separate
additive admission test, including its old private-wrapper mutation. No alias,
constructor, inference, extra owner, provider/private-finalizer authority,
native owning ABI or mixed-package public-return qualification is granted.
Core instructions, representation, ABI, grants and proof scope are unchanged;
existing programs need no grammar migration. Tools5e3266e10 build0 in
34.974328577 seconds; focused44 pass0. At cd266a079, the representative
public/imported gate passes 48 Reference/96 native observations and 310 expected
statuses (294 zero/eight trust1/eight S_ENTRY2), retiring16 executables
(512000 allocated bytes). Full2867 passes at the same stable pin in386.214s
(389.211213277 supervised). Private/local/chain runtime and later FP integration
are not inferred. See the [finite evidence](../research/results/public-envelope-call-returns-linux-20261117.json);
no history inflation, helper-entry timing, performance, cost or native theorem claim.

## Draft 263 / contract 275 — private native expression boundaries

Reviewed sources4a131e840 and5b1ac01d2 add exact representation constants,
conditional/native math expressions, private scalar call policies, scoped host
floating controls and retained floating inputs. Public word-bit ABI/grants remain.
The region tag uses scalar native fallback in this revision; additional region
fusion/RV64D support is not claimed. Conflicting reserved math C symbols now
refuse native export; rename the provider symbol. Paired D264 preserves these
clauses alongside S022. Local build/GCC/Clang/focused44 and collision controls
pass at048d; [retained evidence](../research/results/native-expression-integration-linux-20261117.json)
records scope and coverage gaps. Earlier full2867 is not a new FP qualification.

## Draft 262 / contract 274 — nested stored owning call arguments

S-MODULE-021 permits a direct checked procedure-call result in an existing
explicit take position of the exact same stored named owning sum. Argument
results gain temporary selected-owner cleanup after success and before later
arguments; transfer occurs once at outer invocation. Existing nominal/provider
identity, public closure, finalizers, loop/profile/resource budgets and native
owning-entry exclusions remain. Opaque payload refinement stays at selected
match bindings. Core instructions, representation, ABI, grants and proof scope
are unchanged. No grammar migration is required; existing explicit-binding
controls retain their behavior. Tools69fc44e9b build0; focused37 pass0. Separate
receiver82150a15f passes1,034 expected statuses,176 Reference/352 native including
exact native order traces. Reused contexts, chain repetitions and controlled
trace rows remain distinct. Forty executable ELFs retired (1,261,568 allocated
bytes). No fresh full suite, whole-agent gain or native theorem is claimed.

## Draft 261 / contract 273 — ambient floating operations

VC-013 extends private native arithmetic to binary64, current-mode casts, comparisons, integral rounding and mandatory fused multiply-add. A closed expression over typed FP inputs can use the host compiler’s contraction settings. The portable operations and their nearest-even admission retain their existing semantics. See the [native environment differential](../../core/tests/integration/ambient_f32/check.py).
## Draft 260 / contract 272 — public-nominal formal returns

S-MODULE-020 permits private/public Source helpers to return their original take
formal of the same exact mapped PUBLIC nominal after scalar work. Public API
closure, private import visibility, finalizer origin, modes and custody remain
checked. Private-nominal S018/S019 and public explicit-provider S014 stay separate;
public-nominal returned Source calls, aliases, constructors and inference stay
excluded. Core moves/calls, representation, ABI, grants and proof are unchanged.

Code/tools9d5c39fa4 qualifies at e7be1a941: corrected33 focused methods and full2856
pass. The first33 failed on four harness import assertions/one root-name KeyError;
test-only6c49 fixed them without compiler changes. Runtime629 statuses are expected
(615zero/10trust1/4public S_ENTRY2): main104 Reference/208native plus local6/12.
The writer actor observes finite events/terminal counts; supplemental hostfe0a0
adds output canaries without relabeling older receipts. No independent entry
timing, allocator or native theorem is established. Twenty executable ELFs were
retired (614400 allocated bytes). Later ports/adler32 merge5a8 has separate33
focused pass and adler Core check0, with no core/Vive/runtime difference vs9d5.
No whole-agent cost/performance gain or independent-history inflation is claimed.

## Draft 259 / contract 271 — private returned-call composition

S-MODULE-019 permits direct returned calls between checked private same-unit
Source stages under S-MODULE-018's exact private mapped nominal, original formal,
one-take and scalar-prefix/extra conditions. Each callee retains its own ordinary
body/custody checks; no leaf/name-return ending test is imposed. Existing global
acyclicity and call height 12 checks remain the sole graph budget. Public/provider/
forwarding targets, aliases, constructors and output inference remain excluded.

Both references and VC-003/VC-012 mappings preserve Core's existing typed calls,
consumed-input exits, success-only outputs, cleanup, representation, ABI and grants.
The earlier returned-call refusal is retained as historical evidence; the additive
direct/chain packet has independent expectations. Implementation/tools bd7b613d8
passes 27 focused methods; qualification at71188affb passes all 50 commands,
64 Reference and128 native observations across eight cells over eight repeated
contexts. Finalizer counts and helper entry remain unobserved. No native theorem,
whole-agent cost or performance claim follows. Source review remains the
integrating owner's separate action.

## Draft 258 / contract 270 — exact private stored-envelope returns

S-MODULE-018 admits an explicit private helper returning its exact private stored
input envelope from the original take formal after scalar bind/assign work.
Mapping, nominal identity, formal origin, custody and conditional cleanup remain
checked. Public helper/result promotion, inferred outputs, returned aliases,
constructors and direct returned calls remain excluded. S-MODULE-014/016/017 and
existing product/Result profiles retain their separate boundaries.

Both references and VC-003/VC-012 mappings use existing Core moves, consumed input
masks and success-only stored outputs; no instruction, layout, ABI, grant or proof
changes. Implementation/tools f3ba2aeab passes 23 focused methods. The finite gate
at df50ab3a5 passes 26 commands, 36 Reference and 72 native observations over nine
repeated contexts/four cells. Finalizer counts and helper entry remain unobserved;
no full-task, performance or native theorem claim follows. Source review remains
separate and must be refreshed by the integrating owner.

## Draft 257 / contract 269 — optional ownership in stored-sum inputs

S-MODULE-017 extends private/public stored-sum consumers with empty/scalar-only
arms while requiring at least one finalized ordinary owner arm overall. Existing
two-field/one-owner arm bounds, exact mapped storage, explicit one take, scalar
extras/output, Source bodies, public closure and finalizer authority remain.
The potentially owning envelope stays linear even for Empty; all-scalar sums stay
copyable. No-owner arms create no terminal duty; owning arms retain their exact
selected cleanup. Nested/pending/extra-owner/inference/constructor/native-owning
permissions are unchanged. S-MODULE-015/016 all-owning profiles and receipts remain.

Both references and VC-003/VC-012 mappings record the bounded shape extension.
Core uses the same typed cases, conditional cleanup, instructions, exits, storage,
word ABI and grants. Implementation 67ae26ef9 passes the 20-method focused
admission suite; independent Reference/native qualification remains pending.
Existing Delivery storage/matching is retained separately. Words, sentinels and
held0 do not establish native exact-finalizer counts or OS once-close behavior.
No native theorem, whole-agent cost or performance improvement is claimed.
Root assigns the paired edition and source review.

## Draft 256 / contract 268 — public stored owning-sum policies

S-MODULE-016 publishes S-MODULE-015's exact stored-sum consumer as a closed
Source-only contract. One explicit take carrier, finalized one-owner alternatives,
scalar extras/results, original provider mapping and private finalizer origins
remain mandatory. Imported calls retain canonical policy/nominal identity; public
visibility grants no provider rebinding, owning-input alias or native owner ABI.
S-MODULE-015 remains the private profile, with its original receipts unchanged.

Both references and VC-003/VC-012 metadata describe the separate public boundary.
Core retains existing typed calls, masks, variants, cleanup, instructions, layout,
ABI, grants and proof boundary. Implementation 876cc78d8 passes the 71-method
focused admission/API suite, including exact schemas and ten refusal neighbors.
The separate public gate at `c4e3e97f0` / tools `876cc78d8` passes 590 expected
command statuses, 104 Reference / 208 native observations, eight exact APIs and
four provider-bound contexts. Two scalar clients and equally factored controls
reuse thirteen retained contexts; no whole-agent cost, performance or native
theorem follows. Native-entry and declaring-provider trust refusals stay distinct.

## Draft 255 / contract 267 — explicit returning match arms

S-OUTCOME-014 accepts either a block or one explicit semicolon-terminated return
after a Source match-arm arrow. Empty return keeps ordinary refusal semantics;
blocks and short returns may mix. Logical arm scope/depth, nested spawn budgets
and authored return statement/source heads remain unchanged. Bare expressions,
implicit returns, arbitrary short statements and match expressions stay excluded.

Surface grammar and VC-003 metadata record this bounded parser extension. The
Core companion continues using existing checked outcomes, return publication,
ownership and selected cleanup without a new instruction, frame grammar, ABI or
grant. Implementation `e6ffd9486` qualifies at `0999ace92`: 37 focused methods,
36 Reference / 72 native scalar observations and separately 52 Reference /
104 native owner-transfer observations. The matched sources each save six tokens;
no full-task, runtime-performance or native-theorem claim follows.

## Draft 254 / contract 266 — private stored owning-sum consumers

S-MODULE-015 admits one explicit private take parameter of an existing checked
stored named owning sum. Every alternative has one finalized ordinary resource
and at most one scalar; extra parameters and output remain explicit scalar
contracts (or scalar Result output). Public helpers, inferred carriers, additional
owners, nested/borrowed/pending payloads and native owning entries stay excluded.
Nominal identity, provider binding authority and private finalizer origins remain
unchanged. Destructive matching and existing duty checks govern settlement,
transfers and trap cleanup; a move does not copy the carrier.

Both references and VC-003/VC-012 mappings record the frontend admission change.
Core retains its existing typed calls, masks, stored variants, instruction set,
layout, foreign grants, native ABI and proof boundary. Implementation is recorded
at `f4719f0f7`; the finite gate at `c1db61819` / tools `7e9e230ad` passes
52 Reference / 104 native observations and 288 expected command statuses.
The separate 65-method focused suite passes.
Earlier control preparation failure and corrected pre-implementation refusal
receipts are retained separately. No native theorem, current full-suite or agent
cost improvement is claimed.

## Draft 253 / contract 265 — bounded private word headers

S-FRAME-001 resolves local monomorphic call-free private word-input holes from
explicit physical caller places. The same per-line overlay feeds both header
passes; original body defaults, modes, result occupancy, public interfaces and
source bytes remain intact. Existing defaults/inherited contracts stay controls.
Unsupported or conflicting evidence requires annotations. The Core companion
continues checking resolved declarations without a new type, ABI or permission.
Finite candidate/control, cache, full-suite and production admission gates pass
at recorded source/tool revisions. No meaningful or whole-agent efficiency
improvement is established by the small annotation comparison.

## Draft 252 / contract 264 — named input forwarding

S-FRAME-001 admits a forwarded input range in value-producing logical calls. The signature supplies the place names and modes. Success values, refusal payloads and visible edits follow ordinary call elaboration.

## Draft 251 / contract 263 — direct parameter groups

S-FRAME-001 admits direct parameter groups on logical procedures, providers and named signatures. Type and ownership information elaborate to the same Core frame.

## Draft 250 / contract 262 — standalone frame operands

S-FRAME-001 permits whitespace-separated place operands on standalone operations and calls. Explicit outputs, error payloads, forwarded ranges and the originating frame are unchanged.

## Draft 249 / contract 261 — statement fragments

S-FRAME-001 admits local and imported statement fragments in the caller’s lexical scope. Expansion preserves the caller’s ownership and failure obligations and rejects recursive references.

## Draft 248 / contract 260 — procedure namespaces

S-FRAME-001 resolves short procedure names in the active namespace and publishes ordinary qualified Core symbols. Place and label lookup keep their own scopes.

## Draft 247 / contract 259 — shared scalar assignment

S-FRAME-001 evaluates the expression in a chained word assignment once and publishes the resulting word to each named place on success. A refusal leaves the destinations at their values before publication.

## Draft 246 / contract 258 — reusable declaration families

S-FRAME-001 allows a module to instantiate a directly imported family and select procedure statements using static booleans. Host leaves keep the instantiating module’s grant. The family definition remains a source dependency for incremental package builds.

## Draft 245 / contract 257 — value access to immutable tables

S-FRAME-001 admits immutable table indexing and row iteration from a declared offset table. Core lookup, destination publication on success, and ordered failure behavior apply to local and imported tables.

## Draft 244 / contract 256 — qualified family operations

S-FRAME-001 accepts dotted operation names as symbols in static family rows. Vector and deque resize share one source protocol while retaining their distinct append operations, exit frames and ownership behavior.

## Draft 243 / contract 255 — enforce logical scalar readonly effects

Correction: concrete readonly checking also visits ordinary generic roots when the method table is empty. The frozen generic swap distinguishes source admission from the run path that already rejected it; explicit edit and Core controls remain unchanged. Three affected conformance entries retain that boundary.

S-FRAME-001 carries ordinary logical input obligations through checked Core effects on both exits, including physical operations and callees. Plain Core proc, physical named-frame, val and edit semantics and ABI remain unchanged. Genuine logical writers need edit; compiled images without the required metadata must be rebuilt. Obligations are never evidence. Focused runtime and package/cache checks pass at their recorded source/build pins; the original production calibration exposed a genuine missing hash edit annotation and two unstaged experiment fixtures. Their follow-up remains separate.

## Draft 242 / contract 254 — floating results and families

S-FRAME-001 accepts floating expressions in return positions and snapshots a tuple of declared floating places before assignment. A private finite float family checks the same arithmetic at both Core precisions.

## Draft 241 / contract 253 — typed floating expressions

S-FRAME-001 evaluates arithmetic on declared floating places at their binary32 or binary64 precision. Copies preserve bits, and an author can read those bits as a word. VC-007 supplies the arithmetic and rounding rules.

## Draft 240 / contract 252 — scalar bindings at control-flow joins

S-FRAME-001 infers the destinations of a scalar expression tuple in the same procedure scope as scalar assignments. The expression parser distinguishes a result tuple from a generic or multi-argument call. Core checks initialization on every incoming edge.

## Draft 239 / contract 251 — complete call frames

S-FRAME-001 recognizes a propagated statement call that supplies every place of a visible, expanded frame with a vacant destination. The frame's success and refusal masks apply to those named places. Expression calls continue to take the live inputs.

## Draft 238 / contract 250 — literal match alternatives

S-FRAME-001 accepts alternatives of the subject’s literal kind in one match arm. The first matching arm determines the result. A shared statement body can have effects, and its subject is evaluated once.

## Draft 237 / contract 249 — nested place expressions

S-FRAME-001 follows nested record fields from a shared root or from storage opened by a scoped edit. Property reads can select a nested buffer or sparse store. Borrowing a nested field preserves its address and owner. The Core checker resolves each field in the declaring module’s visibility scope.

## Draft 236 / contract 248 — storage properties

S-FRAME-001 resolves length and capacity on the checked receiver. A named alias, loan or exclusive child observes the same storage operation as its physical spelling. User-defined record fields retain their normal projection rules.

## Draft 235 / contract 247 — conditional word operands

S-FRAME-001 supports nested conditional words inside expressions. It evaluates the condition and selected arm in source order. Arithmetic and call effects follow the same Core rules as stand-alone expressions. A refused computed operand cannot publish its enclosing assignment.

## Draft 234 / contract 246 — destinations introduced by direct calls

S-FRAME-001 can introduce a typed local in a vacant formal position of an expanded, visible procedure frame. Existing destinations keep their types. Explicit type arguments specialize a generic result, and scoped result roots follow the supplied input places. The call’s Core exit masks govern later uses on both edges.

## Draft 233 / contract 245 — quoted byte sets

S-FRAME-001 accepts a literal byte set as the right operand of `in`. It evaluates the word once and tests membership in the decoded bytes. Every decoded octet has its usual value, including zero. This uses the existing Core comparison and word operations.

## Draft 232 / contract 244 — scoped record field bindings

S-FRAME-001 accepts one forwarded field range in an ordered `with edit` or `with move` pattern. A declared field supplies its name and instantiated type. Explicit prefix and suffix bindings occupy their usual positions. Field publication and cleanup follow VC-005 on both exits.

## Draft 231 / contract 243 — imported record fields and shared failure handlers

S-FRAME-001 uses the directly imported provider’s field names and substituted types for packing, destructuring and scoped edits. A public alias can expose the same open representation. Private records and resources keep their Core visibility. Captured source replay reads the same provider interface. A block can route propagated refusal to one named handler with the field cleanup required at its entry. VC-005 retains its existing ownership and loan rules.

## Draft 230 / contract 242 — offsets for literal table rows

VC-016 admits a companion offset table for variable-length literal rows. It starts at zero and records the cumulative element count after each data row. It has the same visibility and checked lookup behavior as an ordinary table. S-FRAME-001 can call either declaration through its ordinary frame.

## Draft 229 / contract 241 — logical foreign bindings and record destructuring

S-FRAME-001 admits a private C symbol with the same signature, ordered vacant places and exit payloads as an authored procedure. Failure-only outputs can inherit their place type. Unpacking a locally declared record can bind a fresh place at its field type. Static families accept quoted byte literals and multiline rows. Core continues to enforce the declaring-module grant, foreign ABI, transfer mode, field ownership and exit occupancy.

## Draft 228 / contract 240 — projection through local record aliases

S-FRAME-001 resolves the fields of mobile records and resources and previously declared local aliases to those types. A generic alias substitutes its arguments into the underlying fields and variant payloads. Core checks the same places and ownership transfers.

## Draft 227 / contract 239 — advancing field cursors

S-FRAME-001 allows ordered packed field reads and writes to advance a mutable word offset after each successful access. A refusal publishes exactly the processed prefix and its endpoint. The existing Core byte operation establishes that each accepted endpoint fits a word.

## Draft 226 / contract 238 — integrated frame calls and owning aliases

Combine explicit frame-call spelling from peer draft225 with the independently qualified exact provider-alias addition. Preserve their distinct admission profiles and source/runtime pins; no native owning ABI or default convention change follows.

## Draft 225 / contract 237 — combine independent admission additions

This edition preserves both parallel draft223/contract235 changes: exact owning-provider aliases and byte-pattern/ordered-guard support. Draft224 lexical-arithmetic support is also integrated, preserving its explicit checked/wrapping scopes and independent peer evidence. Alias runtime stays qualified at fe3a44bec, independently from later byte-pattern source.

## Draft 223 / contract 235 — exact owning-provider aliases

S-MODULE-014 admits a zero-binding forwarding declaration to an immediate public explicit provider with an existing stored owning outcome. It copies the exact checked contract and retains the one ordinary take-owner/scalar-extra gate. Bound arguments, authored-helper targets/chains and incoming owning outcomes remain excluded. Core uses the same calls, exit masks, variants and finalizers; no instruction, ABI, grant or native proof changes. Alias-specific qualification remains separate from earlier explicit-helper receipts.
## Draft 225 / contract 237 — frame calls with visible signatures

S-FRAME-001 resolves an ordinary procedure as a frame call when its explicit continuation, forwarding operands or operation condition select that convention. The physical argument positions, loan origins and refusal payloads retain their Core meaning.

## Draft 224 / contract 236 — explicit word arithmetic for logical procedures

S-FRAME-001 admits a lexical choice of checked or wrapping 64-bit arithmetic. The frontend emits the existing Core word operations. Source modules choose their own semantics independently of the importer.

## Draft 223 / contract 235 — byte-pattern matches and ordered guards

S-FRAME-001 accepts exact byte-string arms over a borrowed byte view and ordered predicates that share a guard exit. VC-007 provides equality over byte views with the same read-only effects as word-slice equality.

## Draft 222 / contract 234 — structured conditions over operation outcomes

S-FRAME-001 allows a fallible operation to drive a conditional or loop. The existing checked success and refusal frames supply the branch values, including owners returned on refusal. Tuple publication retains source evaluation order and simultaneous assignment semantics.

## Draft 221 / contract 233 — consecutive byte fields

S-FRAME-001 adds typed field sequences over byte views. The frontend snapshots the initial byte offset and emits each checked access in source order. A refused field leaves earlier publications observable. Core uses the existing byte layouts and per-field refusal rules.

## Draft 220 / contract 232 — ordered results and shared place declarations

S-FRAME-001 adds positioned vacant formals, return of taken inputs, named frame states and lexical default place types. Calls bind results in the order declared on success. Record construction and destructuring can forward named fields. Static statement loops accept tuple rows. Core applies its existing physical occupancy, record field and loan rules to the expanded procedures.

## Draft 219 / contract 231 — borrowed values and record field reads

S-FRAME-001 extends borrow expressions to local bindings and return operands. A named scalar field read uses the declaring module's visibility and duplication rules. VC-005 admits same-view position fields alongside ordinary state inside a private anchored record. Packing and unpacking check the exact origin of each position.


## Draft 218 / contract 230 — shared place types and byte writes

S-FRAME-001 allows module-local place types and same-named call forwarding. Static iteration infers local words from each instantiated body. A streaming write returns the next offset on success and preserves the bytes that fit on refusal. VC-007 accepts literal source views in byte operations. The caller's frame layout and both continuations retain their existing meaning.


## Draft 217 / contract 229 — logical procedures in physical modules

S-FRAME-001 adds grouped parameters, explicit fresh outputs on either exit, typed calls, scoped record patterns, declaration families and indented control flow. A borrowed result retains its caller origin, and a partially initialized failure result remains observable by a Core caller. See the [logical frame source](../../surface/spec/SPEC.md#physical-frame-procedures).

## Draft 215 / contract 227 — combine independently reviewed profiles

Integrate S-MODULE-014 direct stored owning returns and S-FRAME-001 physical
frame procedures, each published or qualified independently as draft214/contract226.
Both additive profiles retain their distinct admission and evidence boundaries.
The integration preserves both teams’ implementation commits and rule text.

## Draft 214 / contract 226 — direct returned stored owning outcomes

S-MODULE-014 admits an explicitly typed Source helper directly returning a
public checked provider's existing stored named outcome. Exactly one ordinary
take input, scalar value extras, copyable binding/assignment prework, exact result
nominality and actual formal origin are required. Existing type/custody checks
remain authoritative. No new carrier representation or settlement policy is inferred.

Both references and VC-003/005/007/012 obligations were reviewed. Core's existing
consumed-input and success-only nominal result frame is unchanged, as are its
variant operations, finalizers, grants, native ABI and trusted compiler boundary.
Earlier standalone authored-return refusals remain at their producing revisions;
new bounded direct returns are additive. Incoming sums, inferred results, aliases,
stored/constructor/nested returns and native owning entries stay excluded.
Existing package controls and the new standalone gate are separate evidence.

## Draft 214 / contract 226 — physical frame procedures

S-FRAME-001 adds Surface source for Core place and exit signatures. Generic, owning, borrowed, multi-output and failure-payload procedures can use named places and explicit continuations. VC-001, VC-003, VC-004, VC-005, VC-006, VC-012 and VC-013 retain their existing Core meaning. A mixed file can keep its Core header and use the new body grammar. Existing value-returning Surface procedures keep their original source form.

## Draft 213 / contract 225 — public Source-only owning contracts

S-MODULE-013 admits bounded same-module public ordinary resources and named
owning outcomes through explicit checked provider operations. Finalizers may
remain private, with defining-module cleanup origin. Owner binding authority
now includes payloads of named outcomes, including zero-input factories. Public
closure remains mandatory. Incoming owning-sum parameters, authored/inferred
carrier returns, forwarding returns, nested payloads and native owning entries
remain refused. No implicit retry, settlement or error policy is introduced.

Private S-MODULE-012 remains compatible. A public sum exposing a private owner
now reports S_VISIBILITY rather than the previous unsupported-profile code;
clients testing that diagnostic should update their expectation. Both specs and
VC-003/005/007/012 obligations were reviewed. Core operations, formal masks,
variant storage, native transport, provider grants and proof boundaries remain
unchanged. Focused component checks are separate from runtime/freshness/cost gates.

## Draft 212 / contract 224 — private owning module alternatives

S-MODULE-012 admits private owning sums and consuming-variant bindings only
when all resource carriers are private ordinary declarations of the same module.
Each owning arm has at most one owner and one numeric/Bool scalar; other arms
remain scalar. Public owning sums, imported carriers, nested outcomes, record
metadata and pending duties stay excluded. The public API remains closed values.
Existing source/provider checks, snapshots, selected cleanup and Core custody
remain mandatory. This is an additive Surface profile; no migration is required.

Both references and VC-003/VC-012 mappings record the extension. Core's existing
calls, formal masks and variants remain compatible without a new Core operation,
ABI, host grant or proof claim. Original standalone refusals retain their
historical evidence; new module controls separately test the bounded adoption.

## Contract 223 diagnostic presentation — inline budget recovery

Automatic-profile refusals also expose the existing whole-program exclusion
categories. Eligibility is derived from those same checks, without widening
the profile or ignoring unused declarations. Explicit-mode and auto diagnostic
messages remain unchanged. The companion Core reference remains compatible;
there is no Core admission, language contract or ABI change.

The Surface driver preserves an inline budget refusal's code, message, location
and exit status while adding structured budget/retry advice in diagnostic
`details`. A retry remains a separate explicit request; no output is published
by a refused emission. Shared/auto selection, admission, source syntax, API and
ABI are unchanged. Both references and VC mappings remain compatible without
semantic edits or a source-lock refresh: the change is presentation in the
exporter, outside the shared Core interface. Independent CLI/request regressions
include an example where shared emission also refuses.

## Contract 223 implementation update — Lean Surface frontend

The standalone compiler, mixed package members and framed procedures now share the Surface expression and statement parser, type elaboration and procedure lowering. Core still admits the resulting declarations. The public Surface syntax, numeric wire representation, package frame conventions and VC rule set retain their existing definitions. [Compiler entry points](../../surface/CORE_INTERFACE.md#boundary-and-entry-paths) · [Reviewed implementation](https://github.com/vive-code-lang/vive/commit/a34778977225be66af033bbbda24b6907a4016da)

## Contract 223 integration correction — module adapter

The module adapter accepts the optional call-role argument while preserving
legacy scalar binding and the existing refusal of imported consuming variants.
This fixes an internal protocol mismatch; it grants no new module ownership
profile. The failed full run at `b654cfeb8` is retained separately from the
passed standalone runtime gate.

## Draft 211 / contract 223 — consuming variant input

Surface VC-003 adds one explicit private opaque `take` input to an owner-bearing
checked variant provider. The input is consumed on both ordinary Core exits;
only success carries the variant. Both immediate and stored destructive selection
preserve exact selected-owner cleanup. Core refusal bypasses the consumed input
finalizer; pre-call narrowing retains it. Existing retained scalar variants and
public ABI are unchanged. Core VC-003 records compatibility with existing masks,
calls and variants; no Core implementation or reviewed-lock change. The six
manual histories and three later cleanup controls remain separate; development
Reference values are not actual file/event or general uncertainty evidence.
No source migration is required for previously admitted programs.

## Draft 211, contract 222 — authored file procedures

Surface bodies can implement a physical Core frame with a fresh word result or an explicit retained result place. A bare return takes the refusal exit. Full-word modular operators and packed byte projections lower to the existing Core arithmetic and byte loads. File modules use the same typed call machinery as packages. Existing Core callers retain their argument and exit conventions. A structured file body may use an ordinary Surface call to another same-file procedure with a fresh word result, including a private declaration.

## Draft 210 evidence update — known writer-prefix progress

Four separately frozen histories at `f3e620676` qualify at `7b5ad55b2`. The
combined run replays original8/acquisition4/prefix4: 32 public Reference / 64 native,
eight private symbolic state observations on reused contexts, three native and
one symbolic same-score faults detected. Commands preserve 193 successes plus
seven expected refusals; runner/supervisor0. A duplicate replay actually writes
[12,12,201] instead of [12,201] with an unchanged report. The Source program,
Core operations, ABI and permissions are unchanged. This explicitly requested
count1 plus adapter stop is not general short-write/unknown-progress or durability
coverage. Both references record evidence under the unchanged draft/contract;
the symbolic private state probe grants no Source/native projection.

## Draft 210 evidence update — writer acquisition and queue refusal

The separate four-case packet `1816b106b` qualifies at `c3f0afac4`: eight additive
Reference / sixteen additive pointer-native observations, plus original-eight
replays. The combined gate retains 140 commands exit0, two missing grants exit1
and five Source refusals exit2; runner/supervisor0. Absent acquisition is observed
without a file read or owner; queue refusal retains Clean until explicit close.
The Source program and original logical/wire packets remain unchanged. Paired
references add evidence only; no rule, ABI, reviewed source or revision changes.

## Draft 210 evidence update — bounded buffered writer

Existing S-OWNER-003/VC-006/VC-011 transitions now have a bounded two-byte writer
control: eight manual histories, 16 scripted Reference / 32 pointer-native
observations, five Source refusals, two missing grants and two detected same-score
semantic faults. Receiver `c56e4e0ab` exits 0; commands retain 100 successes plus
seven deliberate refusals. The first POSIX header-ordering compile failure is
preserved. Partial writes, durability, general RP-01 and native refinement remain
outside the result. Both references and their manifest add the same evidence;
no language/interface/admission contract changes, so draft/contract revisions and
the reviewed Core source lock are retained.

## Draft 210, contract 221 — ordinary pure setup completion

S-TASK-001 permits ordinary early parent return and exact-error Result propagation
before launch. These paths create no child or observation; public spawn authority
remains a whole-function bound. Continuing paths still settle launched work with
the selected immediate await. Setup checked failures remain traps rather than
application or launch Err0. Helper purity, exact nominal errors, lexical bindings
and all capability/capture budgets stay unchanged.

The independent six-case packet and two native controls are frozen at `528f31ddc`
after an isolated prototype, without receiving its outputs. Historical propagation
and early-return selectors are explicitly promoted; their packet bytes remain
unchanged. Development checks pass 113 methods per Python mode. Receiver
`885319776` passes 12 Reference / 32 native observations, all 48 commands exit 0.
Twenty native observations make no launch attempt; four observe actual EAGAIN.
Core uses existing branches/returns/calls and
exit contexts; no operation, ABI or reviewed source-lock change.

## Draft 209, contract 220 — pure outcome matching before task launch

S-TASK-001 admits exhaustive matching over known copyable Source outcomes in
pure setup before the terminal task scope. Arm-local payloads remain local;
ordinary assignment may select outer snapshots used at dispatch. Application
Err0 remains data. Setup traps precede launch, including an armed refusal.
Prelude propagation, early return and wider capability/effect rights remain
excluded. The original outcome-input packet is preserved; its former match
refusal is deliberately promoted with a separate positive regression.

The Core companion records existing branch/word lowering. No Core source,
operation, ABI or reviewed-source lock changes. Development checks pass 109
methods per Python mode. Receiver `c3a569224` passes 12 Reference / 32 native
observations and all 48 commands exit 0. The six manual histories and two native
controls were frozen after implementation work, without compiler outputs; they
are independent expectations, not preimplementation registration.

## Draft 208, contract 219 — scoped readonly Words workers

S-TASK-001 admits one exact incoming Words root in both computations. Two checked
private frames turn it into distinct incoming span views at dispatch, preserving
existing Core local-capture and unique-actual rules. All five outcomes remain
distinct; only both-success exposes values, while unstarted yields Launch0 and
other refusals trap. Full-word data narrows inside its reader, not before launch.
Both helper/slot/line budgets and child-loan settlement remain mandatory.
The packet frozen at `b9e98035d` includes eight manual contexts and two native-only EAGAIN controls,
including invalid-for-reader data. Development checks pass 102 methods in each Python mode,
six Core variants and eight development Reference rows. Receiver `027c0d8eb`
passes 16 Reference / 40 native observations, all 56 commands exit 0, including
eight actual EAGAIN observations. Reference backing remains unobserved.
The Core companion uses existing operations and retains the reviewed `87c38d5e3`
pin; no new ABI or theorem is implied.

## Draft 207, contract 218 — mixed Surface and Core packages

VC-001, VC-002, VC-003 and VC-005 apply to a named procedure independently of its body language. A mixed interface can project a split Core exit into a Surface constructor. Core checks value refinements, ownership, scope and effects on the linked call graph. The package interface, source maps and compiled dependencies carry those declarations through separate compilation. The [independent cases](../../surface/tests/package-interop/independent/CASES.json) and [package replay](../../core/tests/integration/packages/mixed_oracle.py) cover the observed outcomes and negative cases.

## Draft 206, contract 217 — copied Source outcome task inputs

S-TASK-001 admits bare named Source-known copyable Result/named outcome inputs
and pure outcome construction/assignment before launch. Every capture receives
fresh complete tag, active payload and padding words, including record payloads.
Replacing local outcomes retains earlier snapshots, opposite-arm inputs and parent
originals. Prelude matching/propagation, owning or Core-backed variants and wider
task graphs stay excluded. Packet89c7ec0b5 fixes eight manual contexts; 95 focused
methods pass normal/-O. At38cf3b4f1,16Reference/36native pass all52commands
with actual snapshot structure, parent-original checks and pthread phases;
private word values/padding remain unobserved. Both sides use existing
Core word workers/frame masks; no instruction, ABI or source-lock change.

## Draft 205, contract 216 — copied record task inputs

S-TASK-001 admits bare named known copyable scalar-leaf record captures and
record-only pure setup. Each argument occurrence is flattened into fresh word
snapshots before dispatch, including a record passed to both workers. Worker-local
field updates retain Source value semantics; parent and opposite-arm records
remain independent. Constructor expressions, outcome/owner captures and prelude
outcomes/propagation stay excluded. Packet 8be1d2f85 fixes eight manual histories;
d5da1f975 adapts unsupported dotted field replacement without changing oracles.
Existing Core word worker formals and frame rules suffice; no Core implementation,
ABI or reviewed source-lock change. At e41088e75, the two-entry gate passes
16 Reference / 36 native observations, all 67 commands exit 0, with separate
Core capture structure and pthread events. Ninety focused methods pass normal/-O;
private task word contents remain unobserved. Latest full2820 precedes this slice.

## Draft204, contract215 — shared incoming readonly byte workers

S-TASK-001 admits one original normal view Bytes parameter to both pure Source
reader computations, forwarding its existing immutable descriptor while scalar
actuals retain fresh snapshots. Explicit-domain byte length/index reads keep
ordinary bounds/nominal guards. Original edit bindings are rejected despite
call-local readonly conversion; windows, stored views, Words, hosts and providers
remain excluded. Packet5441b0e09 freezes eight manual histories and native-only
EAGAIN. Core already supports immutable byte sharing; its companion clarifies
that exception without changing instructions, ABI or reviewed source lock.
Atfbaa8e022,16Reference/36native pass all52commands with unchanged input/canaries,
actual immutable descriptor sharing and separate scalar captures.85focused methods
pass normal/-O. First receiver =-shorthand parser failure is retained separately;
latest full2820 precedes readonly sharing. No general race/native proof follows.

## Draft203, contract214 — copyable record payloads in worker outcomes

S-TASK-001 composes known scalar-leaf record fields inside pure Source Result and
named outcome outputs. Logical fields retain existing flattened widths, snapshots,
nominal identity and tag-directed guards. Scalar task actuals, ownership and
Core-variant exclusions stay unchanged. Packetbcba380dd freezes unequal4/5word
workers and eight manual histories. No Core instruction/ABI/source-lock change;
native gate pending and private task words/padding remain unobserved forecasts.

## Draft202, contract213 — direct scalar-leaf record workers

S-TASK-001 allows direct known copyable record outputs with nonempty scalar leaf
layouts. Existing nested snapshots, field updates, projections and destructuring
compose under unchanged type/layout budgets. Outcome-record payloads, owning
records and compound task captures remain excluded. Eight manual histories were
frozen8c1db0fd8. Generic output cell lists already cover joined cleanup; no Core
operation/ABI/source-lock change. Native gate pending; internal words unobserved.

## Draft201, contract212 — Source named outcome workers

S-TASK-001 generalizes copyable worker output from Result to Source-defined named
outcomes with scalar fields. Existing constructor/match, exact nominal identity,
active-tag guards and width budgets remain. Every vacant output cell participates
in joined cleanup; Empty is a normal value. Core-backed variant mappings, records,
owners and compound task actuals stay excluded. Packet873b3c29b fixes eight
manual histories before admission. No Core type/opcode/ABI/source-review change;
normal native gate pending and private padding remains an unobserved forecast.

## Draft200, contract211 — exact-error propagation after join

S-TASK-001 allows existing? on settled scalar Results after immediate await.
Exact nominal error matching remains required; the shared Fault0 control
deliberately shares application/launch error words while native phases differ.
Joined worker traps precede tail propagation; earlier tail guards retain their
order. Prelude propagation and treating observations as Results stay excluded.
Eight manual histories were frozen d4047dd15. Existing Core copies/returns and
join edges suffice; no Core operation/ABI/source-lock change. Fixedae004040b
passes16Reference/36native and60Source normal/-O methods; full2796 predates it.

## Draft199 correction — imported public effect bounds

Preserve original Source export identity separately from root/native visibility.
S-EFFECT-001 already bounds every public declaration; before correction, an invalid
public relay refused alone but inferred authority when imported. The retained
counterexample is lib2/S_EFFECT versus entry0. Imported public omission/explicit
empty now retain their bounds, while genuinely private inference remains. No
effect spelling, public API fingerprint, Core operation/ABI or source-lock change;
both specs clarify the same existing rule.

## Draft199, contract210 — visibility-neutral closed workers

S-TASK-001 applies its loaded-body/type/effect checks to public and private
Source helpers alike. Before implementation, root-public packet7d44e9f45
refuses S_UNSUPPORTED while its imported control already Source-admits; this
normalization difference does not justify different worker eligibility. The
eleven numerical histories are reused, not new values. Public declared/transitive
spawn still refuses, and dependency body edits invalidate stale editor revisions
without requiring API changes. Generated Core workers stay private; Core rules,
ABI and reviewed source lock are unchanged. Native qualification pending.

## Draft198, contract209 — exact-error propagation in pure workers

S-TASK-001 admits existing postfix? inside closed pure Result worker/helper
bodies. Exact nominal error matching remains required. Application forwarding
is ordinary Result transport, independent from worker traps and launch refusal;
parent setup/tail propagation stays excluded. Packet e723c9f1c reuses eight
original histories and adds three labeled post-model join holdouts. No new Core
operation/ABI/source-review change. Fixed3d1f729a4 passes22Reference/48native
observations and37Source normal/-O methods, with reused/additive histories separate.

## Draft197, contract208 — scalar-payload Result workers

S-TASK-001 allows closed pure Result workers and ordinary post-join matching.
Application Err0 is an initialized tag/payload value, independent from launch
Err0 and joined Core traps. Existing procedure emission already provides vacant
multiword outputs; parallel lowering now restores/drops every occupied cell on
its five edges, including mixed scalar/Result widths. Independent eight-case
packet10679ebab precedes admission. Both specs reviewed; Core operations/ABI/
source lock remain unchanged. Fixed2cc34366f qualifies16Reference/36native
observations;32Source checks pass normal/-O. Earlier full2773 predates this slice.

## Draft196, contract207 — pure scalar setup before a task scope

S-TASK-001 allows existing scalar setup before its one terminal top-level scope.
Setup guards precede capture and launch; no early return, resource/provider/view
or effectful helper is admitted. Independent six-case packet67682b9e7 includes
separate actual launch refusal and armed-refusal/setup-trap precedence controls.
Both specs reviewed: this reuses Core control flow, ABI and dispatch unchanged;
no source-lock refresh. Native qualification is pending.

## Draft195, contract206 — scalar control after join

S-TASK-001 reuses ordinary scalar branches, count/while loops, break/continue
and early returns after the immediate await. All paths still return; live task
observations and new spawns remain excluded. Closed scalar node/helper checks
apply recursively. Both Core call modes already emit the required control flow;
no Core operation, ABI, native runtime or reviewed source lock changes. The new
manual packet was frozen at958ffc817 before admission. Native replay pending.

## Draft194 editorial follow-up — serial traversal evidence

Both VC-014 references link the finite serial Source loop/window composition.
Original logical indices, visible writes on refusal and parent re-edit are
observed; callback event counts and generic Plan binding remain open. This is
composition of existing admission, with no grammar, Core/ABI, manifest contract
or source-lock change. S-TASK-001 fixed-replay links replace its pending label.

## Draft194, contract205 — joined scalar child execution

S-TASK-001 admits one complete function scope with a child, foreground private
scalar call and immediate await. Both modes generate real checked workers and
distinct captures. Joined failures trap; unstarted returns represented Err0
without serial fallback. Working-tree original8+ordered contexts pass18Reference
and40native calls including Linux thread counters/real launch refusal. Initial
unstarted-path missing word restoration caused Core liveness refusal; corrected
without changing oracles. Fixed9467424a4 replay now passes on GCC and Clang over the same corpus. Core companion reviewed;
operations/ABI/source-lock unchanged by this Source-only connector.

## Draft193, contract204 — bounded explicit spawn authority

S-EFFECT-001 admits !{spawn}/!{} on ordinary Source bodies, propagates declared
requirements across acyclic calls and fingerprints explicit public effects. Old
omitted-effect APIs stay byte-identical. Module/editor tests preserve contracts
and exact body selection. This does not implement spawn or grant Core authority;
Core companion reviewed, operations/ABI/source lock unchanged. Initial new module
test used unsupported quoted-import syntax; corrected to existing import lib.

## Draft192 editorial supplement — native worker placement

Correct Core VC-008 to match Native/Instructions.lean: the right worker runs on
the pthread and the left in the caller. Both finish before outcome selection.
Source VC-008 already leaves placement to the target, so its semantics and all
shared admission contracts remain unchanged. No compiler, ABI, source-lock or
contract revision changes. Correct both VC-008 target descriptions: repeated
Source scalar names/literals need distinct physical snapshots; parallel allDiff
also applies within an arm and readonly certification does not waive it. Source
two-spawn lowering must preserve two fallible
launch gates; one Core dispatch is only a one-child/foreground pair.

## Draft192, contract203 — bounded copyable owner metadata

S-RECORD-023 admits exact local scalar-leaf records within one-owner metadata,
keeping at most four flattened words and one child duty. Construction snapshots
all leaves before transfer; unpack installs child cleanup before checking all
leaves and restoring logical records. Scalar-only worker text is unchanged.
Fixed gate45fbe5010 passes16Reference/32pointer/32value, six static actors and
separate16Reference/16pointer admitted routing faults; all56 expected statuses
and runner/supervisor0.105affected Source normal/-O0. A durable full checkpoint
passes2160tests/226.519s with actual testexit0; original interrupted2160OKtext/
exitunknown/outer143 stays independent. Both references
reviewed; Core operations/ABI/source lock unchanged. Initial Source errors from
copyable typing applied to the raw child were fixed; a separate unknown Bytes
type priority adoption preserves the original frozen forecast and failed logs.

## Draft191, contract202 — fresh owning-result propagation

S-RECORD-022 selects a private scalar-input factory Result into a fresh product
binding, or returns the exact scalar error immediately. Fixed gated5d0c0ba7
passes12Reference/24pointer/24value, six static actors and38expectedstatuses with
runner/supervisor0;98affected Source normal/-O0. No admitted runtime-fault cohort
is claimed for this packet. Early Err requires other duties
settled. Ok installs cleanup before subsequent operations. Stored/nested/loop/
assignment propagation and public owner ABI remain excluded. Both specs reviewed;
Core operations/ABI/source lock unchanged. The first Source3-method run rejected
stored propagation earlier as S_RESOURCE rather than forecast S_UNSUPPORTED; its
saved failure and separate informed adoption preserve the original frozen packet.

## Draft190, contract201 — exact named private carrier returns

S-RECORD-021 admits a private taken carrier returned by its exact named binding.
Scalar extra inference, whole selected-arm transfer, vacant result on failure
and fresh caller duty reuse existing Core rules. Public ABI, direct return calls,
constructors, different contracts and propagation remain excluded. Fixed gate9026e600a passes12Reference/24pointer/24value and six static actors;
all38 expected statuses and runner/supervisor0.94affected Source methods pass
normal/-O. No admitted runtime-fault cohort is claimed here. Both specs reviewed;
Core implementation/ABI/source lock16c39a49d/814paths are unchanged. One older
synthetic malformed factory now refuses earlier as missing take S_RESOURCE,
replacing its former S_UNSUPPORTED expectation; frozen receivers are untouched.

## Draft189 evidence supplement — consumed terminal errors

The fixed Source gate at `79dbedc84` passes twelve Reference and twenty-four
observations per native form, three static refusals and two admitted routing
faults; all53 expected statuses and runner/supervisor0. Both references now link
that separate evidence. Admission, Core review16c39a49d/814paths, ABI and contract
revision remain unchanged. A separate full Source checkpoint at08c23118b passes
2145tests; the older c137 outer143 receipt remains unresolved and retained.

## Draft189, contract200 — private consuming owning-result inputs

S-RECORD-020 admits one explicit private take carrier parameter, scalar extras
with existing inference, and scalar/ordinary scalar-Result output. Caller actuals
and guards precede transfer; callee entry owns conditional cleanup and consumes
the typed input on both exits. Both emitters allocate one typed place rather
than copied outcome words. Source controls and four development eager/lazy Core
products pass. Fixed gate3523a9d2c passes20Reference/40pointer/40value, six Source
refusals, four cleanup structures and four wrong-arm Core refusals; admitted
Source route faults remain separate. All60 expected statuses and runner/supervisor
match;150Source normal/-O0. Core operations/ABI/source review unchanged. Whole-carrier returns and public transport stay closed.


## Draft188, contract199 — stored private owning results

S-RECORD-019 admits one fresh typed factory-result local and destructive named
match. Conditional trap cleanup finishes an active Ok product, while Err drops
only its word. Normal match restores the saved outer trap before arm guards.
All143 affected Source controls pass normal/-O; four development Core products
admit across inline/shared and eager/lazy modes. The first lazy attempt omitted
its required temporary-output setting and refused before emission; its receipt
is preserved separately. Original9contextsfc0255571 are7reused+2additive; informed
route/structural controls3b0ce3bc9 remain separate. Fixed gate883cf08c7 passes18Reference/36pointer/36value, five Source refusals,
two wrong-arm Core refusals and two separately admitted Source route faults.
All57 expected statuses and runner/supervisor match;143Source normal/-O0.
The initial receiver rejected the actual earlier liveness message; its correction
retains the exact product/finish check and original failed receipts. Core
operations/ABI/source-lock unchanged. Original S018 stored-refusal receipt
remains historical; its component actor is now an explicit S019 positive.


## Draft187, contract198 — immediately matched private owning results

S-RECORD-018 admits explicit scalar-input private factories returning one product
on Ok and no owner on Err, consumed by immediate exhaustive matching. Typed Core
variants preserve Source Err0/Coretrue versus trap/Corefalse. Normal-error paths
settle duties explicitly; no implicit copy/storage/propagation/public owner ABI.
The Core-only prerequisitefd3906f33 passes3Reference/6pointer/6value plus one
precise leak refusal. Fixed Source qualification at `b826f28cc` passes14Reference/28pointer/28value,
five static actors and two informed route fault products;55expectedstatuses,
runner/supervisor0.136affected Source and separate60compatibility methods
pass normal/-O. Core source/ABI/lock unchanged.
Original7-case freeze5cd0b0c6c and informed post-implementation route fault
d322d8d8a remain separate; Source policy refusal is not allocator injection.


## Draft186, contract197 — direct private product call returns

S-RECORD-017 admits a complete private Source-body call as an exact product
return operand. Existing call typing/evaluation/consumption and distinct vacant
outputs carry the duty directly; no synthetic Source local or general expression
move is introduced. Constructor returns remain excluded. Six reused contexts
and one additive argument-timing context are frozen at8d485e190 before code.
Fixed qualification at `4b6e8a81a` passes14Reference/28pointer/28value, five
static actors and two separately admitted Source routing faults (frozen11 vs12).
All124 affected Source methods pass normal/-O;55expectedstatuses and
runner/supervisor0. No Core code/ABI/source-lock or origin-facts grant.


## Draft185, contract196 — exact-child private product conversion

S-RECORD-016 admits a different private product result from one take product
input only when their exact Source child nominal matches. Explicit unpack/repack
keeps distinct product layouts and staged cleanup; there is no nominal cast or
implicit move. All five frozen Source refusal codes match. Existing typed Core
products, calls and vacancy/move rules suffice; no Core source/ABI/lock change.
Fixed qualification at `4da4a0ed0` passes12Reference/24pointer/24value, five
static actors and two separate Source fault products preserving both public
APIs. The fault produces the frozen11 instead of12;116affected Source tests
pass normal/-O. All55 expected statuses and runner/supervisor exits match.


## Draft184, contract195 — private raw-child factories

S-RECORD-015 selects one explicitly typed private take raw-child input for an
exact child-matching direct product result. Existing named returns and fresh
caller bindings transfer custody; metadata guards retain the current raw or
packed cleanup duty. Scalar-extra inference remains available. No pure
acquisition factory, rewrap, owning outcome or public owner transport is selected.
Fixed-revision normal-CLI qualification at `0aa1286f3` passes twelve Reference,
twenty-four pointer and twenty-four value observations, four static actors and
two separate informed faults. All 109 affected Source methods pass normal/-O. Core move, typed vacancy and
raw take transport already suffice: no Core source/ABI change or lock refresh.


## Draft183, contract194 — direct private product returns

S-RECORD-014 admits a same-nominal direct wrapper result from one explicit private
take input. Named return transfers the exact duty; a fresh caller binding receives
it only on success. Typed result formals are vacant on entry/error, and existing
Core move/occupancy rules carry the value. No implicit name-assignment move,
wrapper factory, owning Result/sum or public result is selected.

Both Core products and twelve development Reference observations pass.68affected
Source controls pass normal/-O; the earlier direct-result refusal assertion has
an informed diagnostic adoption, preserving its first failures. Fixed-revision
native qualification at5617725a0 passes12 Reference/24 pointer/24 value,
four static actors and two separate informed faults.103affectedSource normal/-O0;
earlier take clients replay as compatibility. Core operations/ABI/source review remain
unchanged; the companion describes existing move and typed vacancy only.

## Draft182, contract193 — private consuming product inputs

S-RECORD-013 admits one explicit private take wrapper input, scalar extras with
monomorphic inference, and scalar/Result output. Caller pre-entry cleanup and
callee wrapper/child cleanup stay distinct; ordinary consumed Err0 remains
successful Source result transport. Both emitters reuse typed owner slots.
The first real shared Core admission caught a duplicate lexical cleanup label;
the epilogue now marks its saved procedure failure root. Original development
failure and unchanged manual cases are preserved. Native qualification atea8771b75
passes12 Reference/24 pointer/24 value observations, four static actors and two
separate informed metadata faults.95affected Source methods pass normal/-O;
earlier local-wrapper runtime cases replay separately as compatibility evidence.
Core typed calls, occupancy, host ABI and review16c39a49d are unchanged. The paired
reference adds no Core rule/proof grant. Wrapper results/edit/view/public inputs,
multiple owners, compound extras and broader resource profiles remain excluded.

## Draft181, contract192 — local private one-owner products

Separate owned products from copyable record flattening. An existing resource in
first position plus bounded scalar metadata admits fresh local construction and
destructive tuple unpack. Metadata guards precede owner commitment; exact live
custody moves child→wrapper→child, with delegated terminal cleanup on traps.
Six frozen misuse forecasts and existing scalar/outcome ABI stay distinct.
Fixed-revision normal-CLI qualification at f4d13eec2 passes eight Reference,
sixteen pointer/sixteen value-native observations, six static refusals and two
separate admitted metadata-fault products. The later full Source suite passes
2,082 methods/301.876s, exit0. Preserve the earlier2,081/311.910s exit1 and its
optional-registry compatibility fix; no failed receipt is relabeled.

Core's existing private resources, pack/unpack and consuming calls suffice; no
Core instruction/checker/ABI/source change is made. The companion reference and
review16c39a49d remain compatible. Existing copyable record rules are unchanged;
wrapper helpers/results, scopes, loops, nested/host/view/pending profiles and
public ABI remain outside this slice. This development notation is not a
production syntax freeze or a general ownership/native-refinement result.

## Draft180, contract191 — private Core resource headers

Route private resource through the existing header parser. Same-module pack/unpack
and imported opaque move remain allowed; imported private pack/unpack reject,
public metadata hides fields/constructibility, within-module projection retains
them, and public resource behavior is unchanged. Both specs distinguish this
Core admission correction from the unimplemented Source owned-wrapper connector.
No checker, ABI or proof rule changes. Independent controls retain the old
prebuilt private-header failure. Fresh incremental build exits0. The first
privacy regression exits1 because its original public-resource forecast was wrong:
all resources were already opaque under unchanged Record.canOpenFrom. Original
fixtures remain181f3e9e3; informed adoption verifies ten expected statuses
(five0/five1) with defining-module/open-import distinctions, harness0.
The internal generator and two-literal controls remain experimental, with no
Source grammar/default/native ownership or whole-agent claim.

Internal follow-up: checked private-product descriptors and their experimental
Core projection do not register Source types, alter grammar/admission, or change
Core operations/ABI. Both paired references remain compatible at D180/C191.
The reused two-case representation replay is not Source-owned-record conformance.

## Draft179, contract190 — field propagation inside cleanup scopes

S-RECORD-011 admits copied fields and complete-RHS? under existing normal using
keep/replace. Rebuild the write only in the selected Ok arm with original root/
field tokens; final checking recomputes metadata and ordinary custody. Restore
record constructors to raw calls before final checking. Non-Result enclosing
functions still reject S_SCOPE early; nested-expression propagation/profile
limits remain. Existing Core calls/guards/cleanup/ABI and reviewed source lock
stay unchanged. Six-history packet709c74258 precedes code. First Source failed
S_INFERENCE from retained checked record syntax; first broader134 failed one old
scope diagnostic after blanket refusal removal. Raw restoration and early Result
admission fix these; final134normal/-O and four real Core admissions pass. Native
qualification at3f82b0fd6 passes12Reference/24pointer/24value, three static
refusals and both products of one admitted duplicate-pop fault;65expectedstatuses
runner/supervisor0. Vector finalizer-error precedence remains unclaimed.

## Draft178, contract189 — ordinary resource field composition

S-RECORD-010 permits a copied field RHS to call ordinary checked retain/take
helpers. Ordinary ownership traversal visits its entire RHS; used-after-consume
remains rejected. Scope markers plus field replacement reject S_SCOPE before
expansion. Pending/operation/host/view/mutable profiles and owning fields stay
excluded. Existing Core calls, custody, cleanup and scalar ABI remain unchanged;
both specs retain the reviewed source lock. Six composition histories with
separate static/fault actors were frozen9a25be408 before code. Source real-provider
check and four Core admissions pass; nativee0890caff passes12Reference/24pointer/
24value, two static refusals and both products of one admitted duplicate-effect
fault. Referenceheap-empty outcomes are separate from unclaimed allocation/native-
free counts. Full2050Source checkpoint exit1 caught two dotted-pattern diagnostic
regressions; parserfixace789994 passes affected42normal/-O. A clean full rerun
is not claimed; raw retention remains pending.

## Draft177, contract188 — copyable record field replacement

S-RECORD-009 admits one-hop exact numeric/Bool and whole-subrecord replacement
in pure copyable Source graphs. Evaluate/guard the complete RHS snapshot before
writing only the selected interval; preserve siblings and saved/callee snapshots.
Nested target paths and resource/provider/host/view/operation graphs remain
unsupported. No Core operation, ABI, layout or source-review refresh is required;
both specs record that compatibility boundary. Public APIs/fingerprints remain
unchanged for unchanged signatures. Original N05 refusal stays historical with
an explicit new admission adoption. Ten literal histories were frozen37e3bfcfb
before implementation; later static/fault forecasts remain separately classified.
Affected89Source methods pass normal/-O; native62ba2527f passes20Reference/
40pointer/40value and four static refusals; both products of one admitted
same-API routing fault are caught by the unchanged original oracle.

## Draft176, contract187 — pure copyable native input composition

S-RECORD-008 adds closed pure scalar/record/outcome input/result combinations
over existing word transport, with a record-bearing boundary. Normalize every
parameter width/start and include records from every input/output arm. Preserve
unused-input tag/active-domain/Bool/padding guards, snapshots, nominal/public
closure and all authority/standalone JSON exclusions. Scalar-only, plain-record
and producer APIs/Core products stay exact where unchanged; refresh only newly
admitted selected API fingerprints. Independent12-history packet84caea52e precedes
production. Old10S_ENTRY controls and new20Source/Core admission commands retained;
component/native qualification pending. Both specs review existing Core export
guards/ABI; no Core/shared/lowering or historical lock change/native theorem.

## Draft175, contract186 — pure native compound producers

S-RECORD-007 admits bounded pure scalar/Bool-input producers with record-bearing
Result/named outcomes over existing Core tag/word transport. Either Result arm
may contain records; retain active leaf guards, inactive zero padding, snapshots,
nominal/public closure and outer native status. Selected new producer APIs gain
layout metadata and require fingerprint refresh. Scalar-only outcomes/plain-record
APIs and emitted Core remain unchanged. Record-bearing inputs and mixed authority
profiles stay excluded. Independent packet3980264dd precedes implementation;
pre-freeze literal mismatch was corrected by Source review without target-derived
oracle changes. Both specs review unchanged Core source/ABI/default/lock; no native
theorem or performance/size/whole-agent claim. Native c471d2e11 passes8histories
16Reference/32pointer/32value,67expectedstatusesrunner/supervisor0. Static/fault
actors and originalSourceoverlayfailures stayseparate; old4API/8Core exact.

## Draft174, contract185 — opt-in compact ELF packaging

S-BUILD-008 adds explicit `build-lib --link-layout compact` for single/group
bundles. Omitted-option flags and manifest shape remain unchanged. The recipe
records strip-all/noseparate-code separately from fatal-warning enforcement and
fails without silent fallback. Readonly data may share executable pages; existing
stack/RELRO and no-writable-executable conditions remain. Both specs review the
unchanged checked Core/value-header boundary; no Core source/ABI/authority/default
or historical lock change. Controls frozen82015fcd6; implementatione65dcf602 and bounded qualification
8a31168be pass16bundles/28reusedcalls,190commands0. Complete delivered bundles
save8,709–8,789bytes after195metadata bytes; platform license text and full
deployment/runtime costs remain open. First dpkg preflight failure is preserved.

Issue #423 internal structural indices separately pass two frozen histories through
four Reference/eight value observations atf362e4fe4, all34commands0. The initial
unused-module inventory failure is preserved; no semantic edition change arose
from the internal lookup reuse. #422 is now qualified and95-member retained.

## Draft173, contract184 — copyable signed loop state

S-NUMERIC-013 removes only the signed pure-scalar count fence. Existing records,
Result/named outcomes and Source-only record payload helpers now compose with
ordinary count loops. Preserve every nominal/snapshot/active-leaf/padding guard,
Err0 distinction and count endpoint/latch rule. Eight independent histories and
three static controls3ff1552e8 precede admission; old419/420Source refusals have
explicit adoptions with original packets unchanged.28 focused normal/-O and8Core
admissions pass; full native pending. Both specs review unchanged Core source/
ABI/lock/trust. Record-bearing native outcomes stillS_ENTRY; no authority/default
change or native theorem/performance/whole-agent claim.

Prior421compact gate passes8f7cc2d0f with168-member verified retention. Actual
report12Ref12nativevalue8O2bundles,106expectedstatusesrunner/supervisor0,8CC0;
original misleading completion banner is retained and explicitly withdrawn.


## Draft172, contract183 — opt-in planning for pure copyable graphs

S-BUILD-007 broadens only auto eligibility to already admitted record/outcome/count
Source graphs. The occurrence algorithm,129saturation, budget-only fallback,
metadata and explicit/default modes stay. Constructors/casts/matches are not
procedure callees and runtime looptrips do not multiply static call occurrences.
Six control rows99b04e109 precede admission:two newrecordSources reuse418oracle,
four unchanged outcome/count rows retain origins.24focusednormal/-O, six exact
chosenCore/map comparisons and12 Core admissions pass; compact runtime pending.
Both specs review unchanged Core source/ABI/lock/trust; no new native authority,
default, speed/size/optimum or whole-agent gain. Prior414+789metadata loss stays.

Prior420 passes at8c8fa6fc1 and retains110members:8CLI16Ref32ptr32value,96expected
statusesrunner/supervisor0,161imports unchanged; staticcontrols/fault separate.


## Draft171, contract182 — signed scalar count loops

S-NUMERIC-012 admits pure signed scalar data in existing count loops. Endpoint
capture, nominal immutable index, continue latch and signed intermediate guards
are unchanged. Preserve the actual full nonnegative u64 endpoint contract; the
stale numeric-001 u32 sentence is corrected. Signed endpoints require explicit
checked conversion; record/outcome signed count graphs remain excluded. Eight
manual histories and three static controls0d4b9c7df precede admission.35focused
normal/-O and12Core admissions pass; full runtime pending. Both specs review
unchanged Core source/ABI/lock/trust; no default/native theorem/cost claim.

Prior signed outcomes pass at815b66bf4:original10output20Ref40ptr40value and
separate4input8Ref16ptr16value;132expectedstatusesrunner/supervisor0,161imports
unchanged. Static actors/fault remain separate.


## Draft170, contract181 — signed copyable outcomes

S-NUMERIC-011 admits signed leaves in existing copyable Result/named outcomes.
Existing snapshots, matching, inference, exact error propagation, active payload
guards and inactive zero padding are reused. Err0 remains ordinary native-success
transport. Record-bearing outcomes retain their Source-only native boundary.
Ten output/wrapper histories95857cf9b and four separate input historiesaa322e766
precede production; four static controls remain separate.58 focused methods
normal/-O and12 actual Core admissions pass; runtime pending. Both specs review
unchanged Core word/frame ABI/source lock/trust; no other signed profile grant.

The prior signed-record gate passes atf8602f72f:24Reference/48pointer/48value,
107expected statuses,runner/supervisor0;165 compiled imports unchanged.


## Draft169, contract180 — signed leaves in copyable records

S-NUMERIC-010 admits existing scalar-leaf/nested copyable records in the signed
Source graph. Existing leaf guards, snapshots, field order and word-leaves-v1
transport are reused; unsigned siblings retain their unsigned interpretation.
Twelve histories beab91a89 precede admission. Four independent boundaries4be2a7859
were written during implementation before target refusal execution; the early
resource-provider diagnosis is explicitly adopted without rewriting its forecast.
31 focused Source methods normal/-O and16 Core admissions pass; native pending.
Both specs review unchanged Core operations/ABI/source lock/trust. No standalone
record JSON, signed outcome/resource/host/count profile or cost claim is added.

The prior signed-shift gate now passes at540de79c5 and retains141 release members;
14 CLI/28 Reference/56 pointer/56 value,133 expected statuses,runner/supervisor0.


## Draft168, contract179 — checked signed shifts

S-NUMERIC-009 admits arithmetic >> (floor) and checked << using existing sar64/
shl recovery. Independent count guard0..63 precedes Core modulo-count shifts,
even zero data/negative signed counts. Unsigned data stays logical with signed
counts. Direct negative literal remains Unsupported; both-constant invalid count
is Constant before Python shifting. Fourteen histories/two static refusals
 d15d9f39c precede production; prior deferred-shift has explicit Source-only adoption.
41 focused normal/-O,20Core/14CLI pass;14 unsigned shift emitter controls exact
against pinned old emitter on same current checked graph, not an old checker/
native rerun. Full gate pending. Both specs review existing Core ops/ABI with no
source-lock/trust/default change; no wider counts/~or compound-profile grant.

## Draft167, contract178 — signed numeric bitwise operations

S-NUMERIC-008 admits &,|,^ for the pure signed graph by removing only their
explicit admission fence. Existing word lowering, signed nominal guards and
mathematical constant bitops stay. Both operands remain eager even for -1 OR;
U64_MAX contextual literals still refuse, -1 masks remainvalid. Ten independent
histories/two carrier refusals b6e5fade5 precede admission.47 focused normal/-O,
14 Core checks and10 CLI development observations pass. Fixed5c16646d0 gate
passes10 CLI/20 Reference/40 pointer/40 value observations; carrier/fault controls
separate,106expected statusesrunner/supervisor0,161imports unchanged.
Both specs review existing Core wordops/ABI, no source-lock/default/trust change.
No unary~,signedshift,compound-profile,native theorem,performance or token claim.

## Draft166, contract177 — checked signed division and remainder

S-NUMERIC-007 admits pure signed /,% with trunc0 and dividend-signed remainder.
Only selected Source result is guarded: MIN/-1 quotient traps, MIN%-1=0 succeeds.
Existing unsigned divmod consumes sign-derived magnitudes; copyselected thenclear
bothtemporary outputs before laterSourceguards preserves error vacancy. Constants
use the same math, not Pythonnegativefloor. Fifteen independent histories and two
constantzero refusals ab7d7205a precede implementation; old deferred-division has
explicit Source-only adoption without changing412 originals or rootnumericcontrol.
43focusednormal/-O,12Core and15CLI development observations pass. Fixed7c13df9ed
gate passes15 CLI/30 Reference/60 pointer/60 value observations, refusal/signfault
controls separate;116expected statusesrunner/supervisor0,161imports unchanged.
Core operation/source/ABI/lock/trust and all remaining profile/bits/shift exclusions
stay. Both HTML editions regenerate; no native theorem or size/token claim.

## Draft165, contract176 — opt-in bounded call planning

S-BUILD-006 adds --callsauto for pure scalar callable exports and native single/
group packaging. Defaultinline and explicitinline/shared profiles/bytes stay.
Memoized call-occurrence DAG counts capped129 selectshared above128; only specific
inline-emission slot/instruction/call-expansion S_LIMIT may retryshared. Normal
checking, unrelated errors and runtime traps never trigger retry. Both failures
retain causes. Auto-only toolmetadata records selected/reason/capped count; public
APIs/fingerprints/ABI/Core text contracts remain unchanged. Existing publication
freshness/no-overwrite applies. Six independent cases e9914b08b precede production;
52 focused normal/-O,12 Core checks and one generated-header development consumer
pass. Full3255c1246 gate passes12 Reference/24 groupnative +single/refusal/mutation
controls, runner/supervisor0 and six actual CC commands0. First harness path
collision failure remains separate. Libraries match shared; auto recorded bundles
add789 metadata bytes, so no size-win claim. No default, optimality, native theorem
or token/performance gain follows. Core operations/source lock/trust unchanged;
both HTML editions regenerate. Jeff's pinned scaling audit and new probes remain
distinct evidence.

## Draft164, contract175 — checked signed products

S-NUMERIC-006 admits multiplication within the existing pure signed scalar graph.
Correct unsigned mulhi with sign-mask contributions, require sign-extension fit,
then check every nominal intermediate. MIN*0/1 succeed; MIN*-1/MAX*2 trap before
later cancellation. Core uses existing word operations/ABI, no source-lock change.
Eleven independent histories and two carrier refusals409377bb0 precede production;
prior signed-multiply refusal has an explicit Source-only adoption without changing
the frozen412 packet.44 focused methods normal/-O,8 Core admissions and11 CLI
development observations pass. Fixed22abcb041 gate passes11 CLI/22 Reference
/44 pointer/44 value observations,22 portable repeats and refusal/mutation
controls separate; runner/supervisor0. Reduced-width signed-high/magnitude agreement is review evidence,
not a native theorem or performance result. Both references retain all remaining
signed compound/operator exclusions and unchanged unsigned controls.

## Draft163, contract174 — bounded signed scalar domains

S-NUMERIC-005 admits negative-bearing int64-range nominal intervals in pure
scalar graphs. Checked unary negation/add/sub/order/conversion and helpers use
existing Core unsigned words with explicit sign-overflow/interval guards; native
C remains uint64_t. Nonnegative domains and eight unsigned emission controls
remain byte-identical. S-TOOL-001 admits canonical negative large decimal inputs
and CLI signed result decoding; raw Core observation stays physical words.
Signed mul/divmod/bits/shifts and compound profiles remain refused. Original20
histories precede implementation; separate boundary forecasts were authored while
production began, before target refusal runs. Legacy declaration-only sources
still refuse for missing functions, now S_ENTRY; originals are unchanged.
Both specs review existing Core operations/ABI/trust with no source-lock refresh.
Development42 focused methods/30 Core checks/20 CLI observations pass. Fixed
fdb4f5184 native qualification passes20 CLI/40 Reference/80 pointer/80 value
observations, refusals/reuse separate; runner/supervisor0. The original full-suite
negative-position failures are fixed9f463f9d3 (1962methods0); later shift guard
6ca2802a3 passes53focused normal/-O. Draft162 record gate passed at948344a7d;
original/informed/reused cohorts remain distinct.

## Draft162, contract173 — callable plain-record word layouts

S-RECORD-006 admits pure public plain-record/scalar callable boundaries with
declaration-order depth-first word leaves, shared factored field offsets and
physical formal maps. Bool/singletons retain one guarded word. Both emitters
validate one layout plan; Core word ABI/headers/host checks remain unchanged.
Existing scalar-only API/emission bytes remain. Eligible record APIs intentionally
replace surface_only with native_words/record_words; refresh cached record API
fingerprints and consume actual generated value-root headers. Bare pointer test
prototypes remain authored/forcechecked. Standalone record JSON, record-bearing
outcomes, provider/owner/host/view and mixed operation profiles stay excluded.
Independent17-history/eight-layout packet precedes implementation; informed
order/lower-bound/group controls remain distinct. Source/Core and development
C consumers pass; full Reference/native gate pending. No Core lock refresh.

## Draft161, contract172 — all-marked count scopes

S-OWNER-012 composes two to four existing same-policy markers with an actual
count-bearing function when every Source acquisition in the complete standalone
implicit one-family graph is marked. Sequential markers count toward the lexical
budget. Unmarked and while-only forms retain old limits; typed/custody rechecks,
private provider authority and existing helper/ABI boundaries remain. The twelve
reused histories and one independent holdout precede implementation. An informed
complete-assignment propagation client and explicit historical N12 adoption remain
separate. Source/Core admission and selected API parity pass. Both clients
separately pass26 Reference/52 native observations at `573e169d9`,169 expected
statuses, runner/supervisor0 and an admitted event-order mutation. Repeated
clients do not add independent histories.
Both specs preserve existing Core operations, ABI, trust and historical source lock.
Authored lexical counts 695/422/346 establish no model-token or whole-agent gate.

## Draft160, contract171 — counted ordinary owner stacks

S-ITER-002 admits up to four live ordinary owners in an already-admitted standalone
implicit one-family graph. Exact loop custody and terminal consume-return/zero-trip
duties remain; explicit instances, imported opaque graphs, helpers and mixed using
profiles keep their existing limits. A derived budget is tracked in checked
metadata snapshots, with two explicit historical Source-only adoptions. Twelve
independent histories/seven misuse actors precede implementation;157 count-focused
methods pass normal/-O. The later `330b8ab8a` receiver passes 24 Reference/48
native observations,159 expected statuses and runner/supervisor0, plus a separate
admitted route mutation caught by exact events despite unchanged values. The
broader checkpoint passes 1,944 Source methods; mocked startup-timeout diagnostics
remain retained.
Both references review unchanged Core operations, ABI, trust and historical source
lock; no new provider layout or implicit finalization policy follows.

## Draft159, contract170 — four ordinary opaque acquisitions

S-OWNER-006 admits four ordinary nested opaque acquisitions with existing LIFO,
branch custody, consuming-before-guard and modeled-trap cleanup rules. Counted
and separately single-owner profiles and incoming helper/provider-call arity stay
unchanged. Existing explicit keep/replace policies remain; no implicit five-cause
error representation is selected. Both references review unchanged Core typed
slots, calls, private grants and ABI. Original 42 two-owner histories and their
model/observer remain historical; the third-owner refusal has an explicit
Source-only adoption, including its imported assertion. Independent four-file
histories and observer are frozen; initial Source and physical probes pass, with
complete qualification initially pending. The later fixed-HEAD `3bb5b8990` receiver
passes62 Reference/124 native observations plus a separate event-order mutation,
with407 expected command statuses and runner/supervisor exit0. The first
mixed-Lean-cache failure remains retained. No Core source/review-lock refresh.

## Draft158, contract169 — frozen-provider native groups

S-BUILD-005 composes the existing bounded group artifact and frozen provider
boundary. One captured/staged closure serves all selected roots, with equality
of every ordered entry/API pair and exact admitted bindings, staged-only native
inputs, and original/staged freshness through completion. Structural selection
errors refuse before provider queries. The earlier Source-only provider refusal
is explicitly adopted without rewriting its frozen packet or receipts. Both
references reviewed: no Core schema, source operation, private grant, import rule,
ABI, default transport or historical review-lock change. Existing unsupported
owner/host/mutable/variant/native-record/foreign-trust shapes remain excluded.

## Draft157, contract168 — native export groups

S-BUILD-004 packages one to eight explicit Source-only public entries into one
Linux library. Existing named roots, Core admission and per-entry generated
value-root headers/API fingerprints remain; the convenience header includes
only those generated declarations. Group manifests inventory every entry and
distributed member. Complete Source admission/freshness and no-replace completion
remain, with explicit flag/case-fold collision refusals. Single-entry/provider
commands are unchanged. Both references reviewed: no Core source, operation,
visibility, ABI, trust grant or historical review-lock change. Packaging alone
establishes no code-sharing, speed, size or whole-agent improvement.

## Draft156, contract167 — frozen checked provider builds

S-BUILD-003 adds explicit ordinary word/readonly Core providers to build-lib.
Original/staged Source contracts and admitted call plans agree; authoritative
staged closure bytes/topology match captured Core files. Generated code reads
private snapshots, preserving lexical scopes and preventing original ABA edits
from entering the binary. Final original freshness still refuses ongoing edits.
Relative regular imports only; no owner/host/mutable/variant/native-record or
foreign-trust expansion. Existing export groups remain Source-only. Core source,
value-root/header ABI and historical review lock are unchanged.

## Draft155, contract166 — callable native library bundles

S-BUILD-002 exposes closed Source exports as native Linux library bundles using
Core-generated value-root C headers. Runtime inputs, current guards and readonly
views remain; the explicit artifact mode keeps existing pointer exports and
standalone builds unchanged. Manifest-last publication refuses existing outputs
and checks Source freshness. Providers/owners/host/mutable/native records remain
excluded. Core HostABI/operations/defaults/review lock are unchanged; renderer/CC
and platform ABI remain trusted, without a performance or deployment-size claim.

## Draft154, contract165 — counted readonly word spans

S-ITER-003 composes existing counts and readonly Words in standalone or complete
all-Source graphs. Complete original/Linked authority, captured limits, immutable
indices, conversion/read guards and child-frame restoration remain. Explicitly
adopt the earlier unused-Word/count refusals; preserve their original packets.
Provider/forwarding, records/resources/host/Bytes and escaping carriers receive
no new grant. Existing Core span operations/word ABI/review lock are unchanged;
finite qualification is separate from native proof or whole-agent cost gains.

## Draft153, contract164 — Source record/byte module composition

S-RECORD-005 extends Source-only record values and byte roots to complete bounded
DAGs, including defining-record/value-only modules and ordinary std.le. Canonical
public closure, record snapshots, existing same-module nested layouts and checked
frames remain. Original/Linked inventories and all unused declarations are
checked. Earlier valid-record/import refusals are explicitly adopted; original
packets remain immutable. Native record entry, borrowed/owner fields, Core
prototype/forwarding/resource/host/Words grants and package search remain outside
the extension. Core source/operations/ABI/lock are unchanged; no new holdout,
constructor-order/native proof, cost or performance result follows from reuse.

## Draft152, contract163 — standalone record/byte value composition

S-RECORD-004 permits existing bounded copyable scalar/Bool record values and
Source-only record outcomes with explicit standalone byte roots. Every function
has an actual Source body; original/Linked authority, field/layout checks,
readonly capabilities, snapshots and partial byte effects remain. Public record
native entry still rejects S_ENTRY. Modules, providers, resources, host/Words
and borrowed record fields receive no new grant. The historical unused-record
actor is explicitly adopted; import-only admission already followed S-MODULE-010.
Core source/operations/ABI/lock and constructor-order/native proof boundaries stay
unchanged. No new syntax, runtime, rollback or cost claim.

## Draft151, contract162 — Source-only readonly Words module graphs

S-MODULE-011 extends Source-defined word-window helpers to bounded rooted DAGs,
including shared dependencies and domain-only leaves. Complete original/Linked
inventories, canonical visibility, readonly single-root capabilities and checked
frames remain. Bytes and Words share only the structural rooted-DAG validator;
carrier/authority checks retain their separate profiles. Existing provider and
forwarding topology, count/Words refusal, grammar, Core operations/ABI and reviewed
lock are unchanged. No implicit package manager, native proof or cost claim.

## Draft150, contract161 — Source-only byte module graphs

S-MODULE-010 admits provider-free Source body graphs within the existing loader
budgets. Complete original/Linked declaration/record/alias partitions, one root,
full reachability and acyclicity are required; shared diamonds and value/domain
leaves are supported. Root public Bytes mode, individual capabilities, visibility,
checked reborrow frames, every guard and partial effects remain. Core binding/
forwarding and record/resource/host/Words graphs are outside this extension.
Core operations/source grammar/ABI stay unchanged; no package search, native
theorem or performance/whole-agent result follows.

## Draft149, contract160 — full-word count iteration

S-ITER-001 now admits zero-based nominal count domains through 2^64-1, matching
the existing normal numeric transport. Immutable index/captured bound and the
strict header retain the quantified unit-latch proof; no unrelated guard is
removed. Endpoint overflow, continue/capture, narrowing and partial writes retain
their semantics. No new default, arbitrary start, unrolling or termination
guarantee. Legacy raw/provider/allocator/capacity limits stay distinct. Core
operations/source/ABI/review lock are unchanged. Separate last-word probes are
arithmetic evidence, not a claim to execute 2^64 iterations.

## Draft148, contract159 — direct checked byte stores

S-LIBRARY-020 implements indexed assignment on exact normal edit-Bytes roots.
Snapshot/check the index, then evaluate/check the RHS, then attempt bytes.store.
Out-of-bounds/byte-width failure takes the modeled Source trap with prior effects
visible and outputs unpublished. Literal byte destinations add no nominal default.
Readonly/Words/host/raw authority and existing provider Result policy stay intact.
Core source, operations, grammar, ABI and reviewed lock are unchanged.

The #385 library composition exposed a linker defect in the already specified
S-LIBRARY-018/019 length projections: imported Source bodies treated input.len
as an imported value. Linking now recognizes only exact normal explicit incoming
Bytes/Words length members before the existing checker verifies the binding.
Raw/nominal/unknown-member/import-value refusals and module graph bounds remain.
Both specifications already describe these projections and existing Core len
operations; no new grammar, ABI or contract edition is introduced by this fix.

The #386 statement-condition lowering emits existing Core comparison edges
instead of a temporary Bool join and retest. Normal operand evaluation, all
checks, propagation and cleanup remain; public contracts, ordinary Boolean
values, Core source/ABI and the reviewed lock are unchanged. Both references
already specify these outcomes, so this internal lowering change retains the
paired edition. Its independent finite behavior gate and generated-text sizes
are distinct from application performance and Core bulk-copy admission.

## Draft147, contract158 — normal readonly view export groups

S-EXPORT-002 admits provider-free normal exact Bytes/view and Words/view graphs
through the existing group command. Whole-graph mutable/host/resource/provider/
operation exclusions, selector bounds, per-entry products and atomic freshness/
completion rules stay intact. Top-level profile is the existing artifact protocol;
each selected API keeps its own ABI profile. Scalar-only outputs are unchanged.
Existing Core named roots, imports, word/view signatures and C packaging suffice;
Core source, ABI, grammar and reviewed lock remain unchanged. Constant sharing
and file-size improvements remain separately measured packaging properties.

## Draft146, contract157 — direct checked Bytes scalar projections

S-LIBRARY-019 admits explicit guarded Byte(input[index])/Count(input.len) from
exact builtin normal readonly/edit Bytes roots. Raw/internal experiments and
broad host/read-only carriers supply no authority. Independent position domains,
selected-result guards and modeled trap publication remain; edit reads are
scalar snapshots, not implicit readonly descriptors. Existing byte windows and
reborrow frames keep their complete authority/cleanup. Ordinary store refusal,
write-then-Err0 and later traps preserve their existing non-rollback effects;
named Change and builtin Result tags remain distinct. Shared view projection
machinery preserves exact old Words APIs and emitted Core. Core source,
grammar, operations, host ABI, allocator and reviewed lock are unchanged.
Independent frozen byte histories/APIs/refusals and finite integration remain
separate from performance, native/Fault theorems and whole-agent gates.

## Draft145, contract156 — direct checked Words scalar projections

S-LIBRARY-018 adds explicit `Value(input[index])` and `Count(input.len)` for an
exact incoming builtin Words/view root. Independently typed positions and actual
selected results retain numeric checks, operand order, modeled trap publication
and existing helper-window cleanup. Pure reads need no provider wrapper. Raw
projections, implicit numeric defaults, semantic-domain spans, mutable/escaping
views and new graph permissions remain excluded. Existing grammar and Core
span operations suffice; Core source, ABI and reviewed lock stay unchanged.
The 24 manual histories were frozen before implementation, with finite
Source/Reference/native gates kept separate from whole-agent or performance claims.

## Draft144, contract155 — static Words window-library aliases

S-MODULE-009 composes existing static aliases with S-LIBRARY-017 window libraries.
Before signature generation, validate the actual direct public ordinarily defined
Words/view target and the complete original/current two-module authority. Keep
the root unbound and exact scalar literals, canonical contracts, order and
retained generated-call revalidation. Unused window bodies are included. Exact
old F13/R10 Sources are adopted separately; their historical packets are unchanged.
Existing provider/helper lowering preserves geometry/argument order, relative
coordinates, parent restoration, encoded outcomes and ordinary trap cleanup;
affected inline requests still use actual shared frames. Core source, grammar,
operations, ABI and reviewed lock remain compatible without changes. Explicitly
reused module/helper histories and Core answers are new alias/explicit integration
observations, not new numerical holdouts/baseline runs, native/Fault theorems or
whole-agent efficiency evidence.

## Draft143, contract154 — whole-root Words aliases

S-MODULE-008 derives static aliases from direct public defined Words/view targets
in a window-free two-module graph. Root binding is forbidden; unbound contracts,
mode and order are exact. Original/current Linked authority and the generated
call are rechecked even without count/window syntax. Independent tests exposed
and fixed missing/self-alias early-return bypasses; the partial run and the
separate test-mutation correction remain retained. A separate additive control
checks an existing scalar alias with an unused Words helper against isolated
pre-feature admission; reconstructed checks are scoped to actual Words aliases.
Scalar/Bytes behavior and
window-forwarding refusals remain. Core uses existing span/word calls, with no
source, grammar, ABI or reviewed-lock change. Reused projected tapes are not new
numerical holdouts/Core baselines or whole-agent/native-theorem evidence.

## Draft142, contract153 — bounded Words window libraries

S-LIBRARY-017 adds exactly two normal explicit-wrapper modules with actual public
Words/view bodies, one client import edge and complete original/current Linked
authority even without count loops. Canonical public type/provider identities
and private-member restrictions remain. Existing whole-root imports and all
provider/helper lowering stay unchanged; shorthand forwarding, extra edges,
projections, count loops and mixed views/resources/hosts receive no permission.
Core's existing frames/operations suffice; no Core source, ABI, grammar or
reviewed-lock refresh is required. Reused histories/Core baselines remain distinct
from new module observations. No native/Fault theorem or whole-agent claim follows.

## Draft141, contract152 — checked Words helper windows

S-LIBRARY-016 admits existing window actuals to explicit readonly Words Source
helpers in the bounded standalone graph. Actual checked frames preserve flattened
copyable inputs/results, open children after later arguments, release them on
ordinary success/trap and propagate the same helper edge without outcome decoding.
Nested windows remain relative to each parent. Affected inline requests select
shared procedures; unaffected entries preserve their route. The exact historical
helper refusal is deliberately adopted separately from the provider-only record.
Core's existing span operations suffice: no Core source, grammar, ABI or reviewed
lock change. Companion rules clarify this boundary; no native/Fault theorem or
whole-agent efficiency claim follows.

## Draft140, contract151 — provider-only Words windows

S-LIBRARY-015 admits half-open actuals only to exact retained Core span providers
in a standalone readonly graph. Ordered geometry precedes later arguments, but
child creation waits until they finish. Existing span.open/call/drop adapters
release children before ordinary publication and payload guards. Helper windows
stay refused; historical cases are not relabeled. Core source, ABI, grammar and
reviewed lock remain unchanged. Core-only open refusal, reused controls, Source
routes, native NULL-empty and tools remain separate. No Fault-finalization or
native theorem follows. Original word-span scalar corpus bounds are historical;
current numeric-domain admission is separately ruled.

## Draft139, contract150 — exact mutable byte forwarding

S-MODULE-004 derives canonical unbound signatures and exact builtin Bytes target
access within S-MODULE-007, including no-count graphs. Original target/public/alias
authority and complete current Linked partitions remain checked; root binding,
private/prototype targets and body editing remain refused. Pure-readonly rules
are unchanged. Core still receives ordinary typed calls/readonly frames; source,
ABI, grammar and reviewed lock remain unchanged. Static execution, explicit
seeded control, reused manual/Core inputs and complete costs remain distinct.

The [module Source-test erratum](../../surface/tests/libraries/mutable-byte-modules/ERRATUM.md)
withdraws the prior masked eight-method pass claim. Corrected original-scope
Source replay against exact24a31 compiler now passes; failed original receipts
and actual runtime/tool evidence remain separate. No production repair follows.

## Draft138, contract149 — mutable byte library reuse

S-MODULE-007 admits exactly two normal client/library modules with actual public
defined byte APIs, explicit wrappers and exact view/edit capabilities. Complete
original/Linked authority is reconstructed even without count loops; private
canonical provider binding delegates to the existing mutable-byte checker.
Pure-readonly module/forwarding admission remains unchanged. Existing readonly
adapters, nonescape, nominal/visibility and mixed-profile fences remain. No Core
source, ABI, grammar or reviewed-lock change is needed; the companion documents
its existing type/frame obligations. New client execution explicitly reuses old
manual effects and Core baseline. Source-only variants, tools and whole-agent
costs remain separate gates.

## Draft137, contract148 — one-call readonly byte reborrows

S-LIBRARY-014 admits explicit view/edit functions in the bounded byte graph and
readonly call actuals from mutable parents. Parent capability stays distinct;
all provider downgrades cross real bytes adapters, even bare/nullary Err, and
Source-helper downgrades cross checked readonly frames. Actual Core must refuse
forged readonly metadata for a writable provider. Exact errors, parent restoration
and prior writes retain their existing meaning. Old S14 and count R04 mixed
declaration refusals are deliberately adopted; readonly-to-edit and escape/multiple-root fences
stay. Readonly Result prototypes remain unsupported. Core already implements the
required type/frame/host behavior; source, ABI, grammar and reviewed lock remain
unchanged. Finite runtime, provider admission and public tools are separate gates.

## Draft136, contract147 — call-local mutable windows

S-LIBRARY-013 admits existing half-open window arguments to mutable provider
prototypes and Source helpers. The distinct capability, ordered endpoint effects,
relative bounds, frame restoration and exact errors remain checked. Source helper
windows use Core frames; prior writes survive refusal/trap. Old S03 admission
refusal is preserved and deliberately superseded by a separate adoption record.
Other whole-root/readonly/mode/escape fences stay. Core already implements this
frame/host contract; no Core source/ABI/grammar/review-lock change. Finite runtime,
loop composition, native-only null extent and public-tool gates remain distinct.

## Draft135, contract146 — whole-root mutable byte capability

S-LIBRARY-012 admits one explicit edit Bytes root with a distinct internal
capability and exact checked retained mutbytes provider binding. Readonly views
remain distinct; whole-graph exclusions, nonescape, ordered effects and existing
Result publication remain. Failed stores, write-then-refuse and later Source
traps retain their separate effects. The initial corpus transport forecast was
corrected to the pre-existing Result Ok0/Err1 contract; originals and disqualified
wrong-tag controls remain retained. Core already supplies these operations and
host range guards; source, ABI, grammar and reviewed lock remain unchanged on the
Core side. Runtime behavior, native-only interval cases and public tools stay
separate; no broader traversal/async/proof/performance claim follows.

## Draft134, contract145 — static byte-library forwarding

S-MODULE-004 extends existing declarations within the S-MODULE-006 Bytes/count
graph. Actual public defined targets supply exact unbound contracts and only
readonly Bytes view access; scalar literal and nominal checks remain. Complete
original and Linked module authority, visibility, nonescape and raw/resource/host
fences remain. Core procedures, windows, staged outcomes, ABI, grammar and source
review lock are unchanged. Static declarations still have no block-editor
authority. Runtime reuse, new prefix rows, normal tools and local source costs
are separately recorded; no whole-agent or general language gate follows.

## Draft133, contract144 — opt-in standalone size profile

S-BUILD-001 admits build --opt s with -Os and platform dead stripping, preserving
defaults, scalar outcomes/raw Core JSON, ABI and atomic publication. Finite
Linux artifacts and mocked Darwin dispatch retain separate scope; byte-input
hosting, new Core table behavior and full deployments are not qualified. Core
source/review lock and Source grammar stay unchanged. Editorial anchor repair
places stable numeric/module rule fragments beside their actual rules.

## Draft132, contract143 — bounded read-only byte modules

S-MODULE-006 admits one normal client importing an import-free byte/count library
through the same checked provider. Canonical public domains/outcomes and private
helper/prototype boundaries remain. Both parsed groups and reconstructed Linked
partitions retain complete structural authority, global unused-declaration and
raw/profile fences; this is not authentication of arbitrary Python facts. Existing
Core frames/provider/ABI/window/outcome behavior and reviewed lock stay unchanged.
Runtime reuse, Source admission, normal tools/edits and whole-agent costs are
separate gates. Existing raw parser diagnostic precedence is preserved.

## CRC program composition at draft131 / contract142

A Source CRC-32 example composes existing Bytes/count/helper windows and checked
bit operations. Both references link its independent checksum and separate
provider-refusal cohorts, actual typed C result publication and precise route
limits. This adds no language admission, builtin, Core source/API or ABI; the
paired edition, contracts and reviewed-Core lock remain unchanged. Correctness
receipts are not performance, deployment, general resources or whole-agent gains.

## Draft131, contract142 — checked shifts with independent counts

S-NUMERIC-004 admits << and >> with independent numeric count contracts and
a direct-literal internal role, preserving no numeric default. Counts>=64 trap
after data/count effects; left shifts guard actual-data bit loss before selected
result bounds. Both-constant invalid operations reject; unanchored computed
counts remain unresolved. S-EXPR-001/EBNF fix the shift tier, lexer longest tokens
and fifteenth syntax example. VC-001/002/012 and SF-010/036 review requires no
Core source, ABI, JSON or reviewed-lock change; existing shl/shr suffice only with
the Source guards. No modulo64, signed/modular/rotate/complement extension,
representation default, native theorem or whole-agent gain is selected.

## Draft130, contract141 — eager numeric bitwise operations

S-NUMERIC-003 admits &, ^ and | with nominal selected-result guards, exact
operation constants and eager once-only left-to-right evaluation. Intermediate
failures remain observable, including absorbing masks; logical short circuiting
is unchanged. S-EXPR-001 fixes the three tiers between addition and contextual
ranges/comparisons. Canonical EBNF and its syntax probe gain the tokens and one
example. Shifts/complement remain deferred. VC-001/002/012 and SF-010/036 review
requires no Core source, operation, ABI, JSON or review-lock change; existing
and/or/xor suffice. The obsolete division exclusion is removed. No native
theorem, storage/default/count expansion or whole-agent token claim follows.

## Draft126, contract137 — leading function-scoped host field captures

S-LIBRARY-010 adds a leading view-binding prefix with exact internal record/slice
handles distinct from incomingHostType. Initializers are incoming-root field-only;
no computed/get/text/public/escaped values. Persistent roots survive temporary
cleanup and loop exits; normal returns/traps settle functioncaptures LIFO with
inline/shared caller separation. Canonical EBNF gains host-capture/tenth example.
VC-001/002/005/007/012/013/018/019 and SF-002/034/036 review needs no Core source/
ABI/lock change. Sourceaccessor baselines cover stablevalues only; Coremanual
qualifies capturetraces. No purity/deepsnapshot/generalview/native theorem/cost claim.

## Additive ordering composition at draft125 /contract136

The existing host length/index/text/count rules compose into a21-line ordering
policy. All36 original stable histories and selected public API match through
actual Source/Core/Reference/safe native. CoreA already has the required Reply
transport and is reused directly. No grammar/semantic/interface contract changes;
paired edition/revision stay125/136. Broader callbacks/Err0/fullword and complete
cost gates remain open. Source-count prefix comparisons are diagnostic only.

## Draft 125, contract 136 — direct checked host text comparison

S-LIBRARY-009 admits ==/!= between two internal checked host text paths with one
record index and optional terminal text index per operand. Exact UTF-8 equality,
left-before-right evaluation, combined failure cleanup and reverse clearing
before Bool publication remain required. Unequal is ordinary false, not trap.
Pure shape selection prevents speculative index checking. Scalar path fences,
public types and parser/Core/ABI/source lock stay unchanged. VC-001/002/005/012/
013/018/019 and SF-034/036 review needs no Core refresh. A separate retained JSON
surrogate input defect uses direct UTF-8 tapes, not a Source/oracle/native fix.
No purity/cache/full ordering/native theorem or whole-agent gain follows.

## Draft 124, contract 135 — checked host slice scalar paths

S-LIBRARY-008 adds checked slice lengths and one indexed host-record scalar leaf
per path. Explicit numeric guards/exact Bool, receiver-before-index evaluation,
index-trap/get-refusal cleanup and reverse success clearing remain required.
Contextual u64 literal positions add no public default; existing Bytes windows
retain their boundary. Earlier index/slice exclusions are adopted only for this
scalar slice; no text values/child actuals/alias/storage/escape/resources.
VC-001/002/005/012/013/018/019 and SF-034/036 review needs no Core source/build/
ABI/lock change. Disclosed accessor controls and informed fixture corrections
remain separate; no native theorem, complete ordering or efficiency claim.

## Draft 123, contract 134 — checked nested host scalar paths

S-LIBRARY-007 admits bounded exact host-record paths from explicit incoming
roots to word/Bool leaves. Full callback paths retain Source order; typed child
handles clear in reverse before guards. Immediate numeric-domain conversion,
nominal closure and total semantic depth64 remain explicit. The earlier nested
exclusion is adopted only for this terminal-scalar slice; no child values or
actuals, indexing, mutation or resource mixtures. VC-001/002/005/012/013/018/019
and SF-034/036 review requires no Core source/build/ABI/lock change. Recursive
authority is Source-only; no cyclic input/native theorem or efficiency claim.

## Draft 122, contract 133 — checked one-hop host scalar reads

S-LIBRARY-006 admits immediate explicit numeric-domain conversion of a checked
host word field and exact Bool reads from incoming host roots. Fresh nominal
schema authority, domain guards, callback order, typed Bool clearing and existing
whole-root/target restrictions remain explicit. S-LIBRARY-005's blanket field
exclusion is adopted only for this bounded slice. VC-001/002/005/012/013/018/019
and SF-034/036 review requires no Core source/build/ABI/lock change. The public
host ABI remains by-value: original caller-sentinel predictions are retained but
inapplicable, not silently made passing. Static values and native-only callback
controls are separate; no general lifetime/native theorem or efficiency claim.

## Draft 121, contract 132 — copyable record payload patterns

S-OUTCOME-013 extends existing refutable binding syntax to exact copyable record
payloads. Canonical binding/inference types preserve snapshots and logical arity;
terminal fallback, scope/discard rules and public ABI stay unchanged. Actual
record-bearing patterns in mixed using functions reject S_SCOPE, while unrelated
record declarations preserve old scalar admission. Ordinary match lowering is
reused. Historical record-pattern exclusions are explicitly adopted with CASES
preserved. VC-001/002/003/012/013/018/019 review needs no Core source/build/ABI/lock
change. No new grammar, qualified/owning/VariantCall/host/generic pattern widening
or general runtime call-count/native theorem/token claim follows.

## Draft 120, contract 131 — copyable structured Result errors

S-OUTCOME-012 admits record-valued errors in private/closed public Source Results.
Exact nominal `?` propagation copies the full active fault and pads the destination
across different success widths. Snapshots, public closure, native compound
S_ENTRY and existing budgets remain. Old private record-error exclusions are
explicitly adopted with CASES unchanged. Separate scalar Err0/direct/propagation
controls and an incomplete-transport discriminator retain their own counts.
VC-001/002/003/012/013/018/019 review requires no Core operation/build/ABI/source-lock
change. No owning/nested/host/generic/native compound widening or theorem claim.

## Draft 119, contract 130 — public mixed Source outcome contracts

S-OUTCOME-011 applies closed public dependency/visibility contracts to the tested
mixed logical payload layouts. Compound inputs/results remain Source-only/native
S_ENTRY, including input-only helpers. Canonical same-shaped records stay nominally
distinct. Prior public N07 exclusions become explicit Source admission with old
CASES retained. Scalar native/Result ABI, logical arity and budgets stay unchanged.
VC-001/002/003/012/013/018/019 review requires no Core source/build/ABI/lock change.
No qualified named-arm lookup, host record carrier, native theorem or token claim.

## Draft 118, contract 129 — private mixed copyable outcome fields

S-OUTCOME-010 admits private named alternatives with zero-to-three logical
scalar/Bool/record fields. Checked cumulative leaf intervals preserve snapshots
and logical arity under existing storage budgets. Public mixed remains excluded;
public sole-record and scalar native contracts are unchanged. Earlier private
N08 is deliberately adopted as admission with historical CASES preserved; public
N07 remains refused. VC-001/002/003/012/013/018/019 review needs no Core source,
operation, ABI or source-lock change. No padding/native theorem or cost claim.

## Draft 117, contract 128 — closed public Source compound outcomes

S-OUTCOME-009 admits public record-bearing outcomes with transitive public
record/sum/domain closure and explicit Source-only helper signatures. API/context
formats retain their separate structured/string conventions. Indirect compound
signatures mark surface_only and native entry selection rejects S_ENTRY; selected
scalar schemas stay small. Scalar Result entries in record-bearing graphs gain
new composition admission through the unchanged legacy word ABI. Earlier N03/N04
private-only exclusions are deliberately adopted as Source positives with their
historical CASES preserved. Privacy, nominal/error identity and Core prototype/
payload exclusions remain checked. VC-001/002/003/012/013/018/019 review requires
no Core operation/schema/ABI/source-lock change. No host record decoder, raw-padding
observation, native theorem or efficiency claim follows.

## Draft 116, contract 127 — private record-bearing outcomes

S-OUTCOME-008 admits private Result record-success/scalar-error payloads and
private named arms with one sole closed record. Snapshots, matching, forwarding,
exact private input inference and exact-error propagation preserve logical arity
separately from bounded tag/word layout. Rebuild derived parameter placement after
inference from current declarations; placement is not type identity or admission
cache authority. A typed-local anchor exposed/fixed stale width with observed
Reference7 instead of expected8; before/after receipts remain distinct.
Public compound outcomes/helpers, Core prototypes, record errors, mixed arms,
scalar-pattern record payloads and nested/owning/host/generic fields stay excluded.
New private compounds are not exported as legacy scalar schemas. VC-001/002/003/
012/013/018/019 review requires no Core operation/schema/ABI/source-lock change.
Source origin tracing declines unqualified record profiles. Original/informed
histories and diagnostic review stay distinct; private padding is not directly
observed by the scalar observer. No native theorem or efficiency claim follows.

## Draft 115, contract 126 — irrefutable copyable record bindings

S-RECORD-003 adds `(left,ready) := expression;`, singleton `(only,)` and optional
multi-field trailing commas. RHS evaluation completes once in the old scope before
binding exact declaration-order scalar/child snapshots. Discards preserve guards;
name lifetime/duplicates, arity and nominal types stay checked. No field-shape
inference, nested/typed/refutable pattern or owner/outcome/host fields are added.
The canonical EBNF and a ninth syntax example include the form. VC-001/002/004/
012/013/018/019 review preserves ordinary call custody/traps and requires no Core
operation/schema/ABI/source-lock change. Pure value and emitted-text checks do
not establish runtime call counts. The separate actor first qualifies the old
ordinary temporary baseline, then distinguishes one vector effect from an
admitted duplicated-RHS policy (8 versus9); no general native theorem follows.
This remains a development syntax choice, without an efficiency/native theorem claim.

## Draft 114, contract 125 — public copyable Source records

S-RECORD-002 admits closed public records with public numeric/Bool leaves and
same-module public record children. Imported construction/projection and explicit
Source-only record helper signatures preserve nominal snapshots. Ordered API
record tables close transitive fields/domains; selected scalar APIs remain small.
Native record entries reject S_ENTRY; no host representation or Core prototype
is selected. Private fields/types/helpers remain protected; the earlier private
Pair public signature stays rejected with explicit S_UNSUPPORTED→S_VISIBILITY
adoption. Ordinary call/group record projections work without local declarations;
invalid nonrecord forms may now reach S_TYPE instead of a syntax diagnostic.
VC-001/002/012/013/018/019 review preserves Core operations/schema/ABI/source lock.
Outcome/owner/loan/host/generic and foreign record-valued fields remain excluded.
This Source reuse adds no native theorem, production ABI or efficiency claim.

## Draft 113, contract 124 — exact private record input inference

S-INFER-002 also admits closed private copyable record inputs from exact calls,
annotated locals or explicit returns. Results and public/Core/owner/host boundaries
remain explicit. Field names or equal layouts do not choose a nominal; unanchored
projections/assignment-only entry guesses reject S_INFERENCE and exact nominal
conflicts reject S_TYPE. Capture entry facts before ordinary body assignments and
recheck every use. S-RECORD-001 retains its snapshots/layout/privacy rules. The
existing bounded fixed point adds no runtime metadata. VC-001/002/012/013/018/019
review requires no Core operation/schema/ABI/source-lock change; explicit/inferred
Source pairs emit identical Core text in the retained cases. Reused runtime rows,
finite tests and annotation reduction establish no whole-agent efficiency result.

## Draft 112, contract 123 — nested private copyable products

S-RECORD-001 admits same-module acyclic private record fields with numeric/Bool
leaves. Recursive construction, projected child records, copies, whole assignment
and explicit private helper snapshots retain independent values. Forward declarations
are supported; direct/mutual cycles reject S_TYPE even when unused. Bounded layout
expansion rejects S_LIMIT before exceeding the current 256-slot producer width.
No permanent two-level nesting ceiling is selected. Context closes transitive
record/domain dependencies. Outcome/owner/loan/host/generic fields, mutable
projections and public record ABI remain excluded. VC-001/002/012/013/018/019
review requires no Core operation/schema/ABI/source-lock change: existing words
and private calls carry the flattened snapshots. Finite tests remain distinct
from a native theorem, production representation freeze or efficiency claim.

## Draft 111, contract 122 — private records in scalar libraries

S-RECORD-001 admits imported libraries' private scalar records behind closed
public scalar wrappers. Qualified record and field-domain identities, private
constructor/type/helper visibility, complete linked declaration partitions and
whole-module source revision freshness remain required. Public record declarations,
record signatures/ABI and nested/owner/loan/host/generic fields remain excluded.
VC-001/002/012/013/018/019 review preserves the existing Core operations, schema,
word ABI and source lock. Core's companion describes the unchanged lowering
boundary; no native theorem, token or performance claim follows. The independent
module packet explicitly reuses earlier numeric histories, and guard-site trace
qualification remains separate.

## Draft 110, contract 121 — private scalar records

S-RECORD-001 implements a standalone private product slice of SX-08/SF-007:
nominal numeric/Bool fields, development positional constructors, readonly
projection, local copy/wholeassignment and explicit private helper snapshots.
There is no permanent three-field ceiling. Context includes record fields and
domain dependencies; public entries retain their scalar ABI. Record-bearing
imports/public signatures, nested/owner/loan/host/generic fields and field mutation
remain excluded. VC-001/002/012/013/018/019 review requires no Core operation,
schema, ABI or source-lock change. First-failing-guard trace qualification remains
open and is not inferred from native trap/sentinel outcomes. This is not a
production syntax/layout freeze or token/performance/native theorem claim.

## Draft 109, contract 120 — module-only consuming policies

S-MODULE-005 admits public Source consuming helper bodies with closed public
resource/signature types, using S-OWNER-004 transfer/settlement. They remain
surface_only and native owner entry selection still rejects S_ENTRY. The prior
private-only valid-signature fixture is explicitly adopted without changing its
historical CASES. Private type exposure and foreign provider bindings remain
refused. Pending/view duties, owning returns and count-bearing take bodies are
unchanged. VC-002/004/012/018 review adds no Core/ownership/emitter/schema/ABI
change; the reviewed Core source lock stays fixed.

## Draft 108, contract 119 — private consuming helpers

S-OWNER-004 admits private ordinary take-owner bodies with one synchronous owner
and copyable nonowner inputs/results. Argument evaluation/guards precede transfer;
the helper settles its owner on normal/refused returns and modeled traps. Older
caller custody remains separate. Linked lexical visibility remains checked.
Existing edit helpers, public provider prototypes and pending/view-duty paths
retain their contracts. Core consumed-input exit masks already support this;
VC-002/004/012/018 review requires no Core code/schema/ABI/source-lock change.
Public consuming Source bodies, owning results and native owner exports remain
excluded. Existing source remains compatible; bodyless public release operations
and prior public-private-signature diagnostic priority are preserved.

## Draft 107, contract 118 — sequential opaque families

S-ITER-002/S-MODULE-005 now permit several canonical opaque resource families
with one checked provider, retaining the whole-graph one-live-Source-owner
limit. Every family requires defining-module bindings and a checked finalizer;
each count helper retains exactly one explicit owner. Equal Core layouts do
not unify Source identities. This removes a declaration-count restriction, not
a custody check or live-owner limit. VC-002/004/012/018 were reviewed: Core
instructions, declaration interface, ABI and source lock remain unchanged.

The unchanged historical N05 two-family misuse now passes profile preflight and
rejects with S_TYPE at its wrong-nominal argument, matching the existing N07
while neighbor, instead of the earlier S_RESOURCE family-count refusal. Its
original CASES forecast and failing run remain retained; maintained tests make
the adoption explicit. Valid draft106 programs remain compatible.

## Draft 106, contract 117 — importing-module count helpers

S-ITER-002/S-MODULE-005 no longer require a count-bearing retained-edit helper
to belong to the resource-defining module. An importing module may retain one
explicit owner and call visible public operations. One family/provider, full
linked authority, private binding/finalizer visibility and existing exclusions
remain. VC-002/004/012 were reviewed: Core instructions, custody checks, ABI and
source lock are unchanged. Draft105 programs remain compatible. This expands
admission without changing grammar or granting new provider capabilities.

## Draft 105, contract 116 — opaque-helper count composition

Surface expands S-ITER-002 to defining-module retained-edit helpers for one
S-MODULE-005 opaque resource family/provider. Complete linked declarations are
revalidated; visibility, exact custody, endpoint capture and existing exclusions
remain. VC-002/004/012 were reviewed together. Core uses the same operations,
exit masks and ABI; its reviewed source lock is unchanged. Existing standalone
programs retain their behavior. This expands admission, not Source grammar.


## Provider inspection signature context — no edition change

Surface's opt-in `edit inspect --context --core-library FILE` exposes the existing
same-model checked-signature context beside the body and provider-bound revision.
It preserves default replies, revision definitions, semantic-error suppression,
the existing writer and final freshness checks. It grants no custody basis or
flow-sensitive facts. Both references and the VC-012/VC-018/VC-019 mappings were
reviewed: Core's checked declaration interface, admission, diagnostics, ABI and
source lock are unchanged. Draft.104 / contract115 remain compatible. This is a
tool transport addition, not a language grammar, runtime or token-saving result.

## Unclosed-block diagnostics — no edition change

The #310 parser fix reports a declaration boundary or end of input as `S_SYNTAX`,
with the location of the unmatched opening brace. These malformed cases use
`S_SYNTAX` instead of the earlier unsupported/name categories; clients inspecting
that specific diagnostic should match `S_SYNTAX`. It does not infer which earlier
brace the author intended to write. Atomic editor rejection preserves the original
file. Both VC-018 references were reviewed: accepted syntax, ordinary errors,
Core admission, generated products and ABI remain unchanged, so draft.104 /
contract115 and the Core source lock stay fixed. Historical diagnostic receipts
and captured installations retain their original authority; this correction is
not a new agent-cost or native-execution result.

## Draft 104, contract 115

Core’s standard library admits zero-capacity hash construction, checked indexed UTF-8 edits, UTF-16 conversion and shared adjacent vector predicates. Shared comparisons retain both residents on refusal. Settling a duplicate consumes it on either exit. The cursor proof now carries a known vacancy across disjoint calls and primitives for every element type. Surface clients use the existing provider boundary for each separately qualified binding.

## Draft 103, contract 114

A disposal duty arising from an open callback keeps that callback’s fault condition through generic forwarding. A mandatory resident can stay live across a non-faulting implementation. Core refuses the same live resident for a faulting implementation. Both Surface inspection modes preserve the public `ifFault` metadata. [Public JSON](../../core/bench/static-methods/conditional-duties.json) · [Checked declaration interface](../../core/design/checked-declarations.md)

## Draft 102, contract 113

Public Core declarations follow nominal receiver duties through private forwarding calls. If an exact override could change the duties, the query identifies a callable application for concrete admission. Surface’s compiled and interpreted declaration readers expose the same result. [Implementation and controls](../../core/design/checked-declarations.md)

## Draft 101, contract 112

Core shared vector queries can lend the entire initialized prefix. The standard library also admits direct mutable adjacent predicates and projected keys, including keys and residents with mandatory settlement. The two independent conformance fixtures exercise the real callback order, mutations, and survivor custody. Surface provider declarations keep their existing scalar interface. [Vector qualification](../../core/bench/vector-dedup-by/README.md#direct-callbacks)

## Internal authored-origin tooling — no edition change

Both references were reviewed for the default-off scoped-origin pilot at
`421180d8b`. It adds internal parse-to-final metadata and a separate custody
index after ordinary checking; it changes no Source grammar, admission,
custody, public visibility, Core operation or ABI. Existing marked-unit public
tool refusals remain. Draft.100/contract111 and the reviewed Core source lock
therefore stay unchanged. The [Source qualification](../../surface/tests/context/scope-origins/results/source-summary.json)
records exact product comparisons and independent fault refusals; it supplies
no new native theorem, public facts basis or captured/edit authority.

## 0.1-draft.100 / contract 111 — slice ordering by element type

Core’s standard library uses a checked nominal receiver to sort either mutable
child stably or unstably, or select a zero-based rank. An invalid rank refuses
with the residents in their original order. The Surface provider boundary carries
the existing scalar result. VC-004, VC-005 and VC-007 cover custody, backing and
resident duties.

The Apple M5 Max run matched all 12 retained ownership and oracle tables byte
for byte across 1,390 histories and 48,460 original resident observations. A
separate consumer returned 897 both from source and from its prebuilt package
after the provider source was removed. [Qualification](../../core/bench/slice-bound-sort/README.md#declared-element-order).

## 0.1-draft.99 / contract 110 — scalar Result patterns inside private resource scopes

S-OUTCOME-007 gains a bounded root-defined same-function admission slice: one
Result pattern after one using marker in the immediate authored function block,
one simultaneous Source owner, explicit keep/replace policy and ordinary error
precedence. Numeric/Bool, either tag, discarded payloads, local Result RHS,
distinct error domains, consumed-owner fallback recovery and fallible prefixes
retain their independently frozen controls. Named sums, nested/before-marker
patterns, loops, imported mixed functions, explicit targets/instances, typed
consuming prefixes and taking RHS calls remain outside this slice. Historical C12 S_SCOPE is retained
and adopted through an explicit new record, never rewritten.

The private transform tracks exact Node identities, moves one actual-list tail
once and returns fresh ordinary syntax for complete final custody validation.
Both cumulative raw-before-clone and final8192 budgets remain; at8192/over8193
programs and older raw/helper normalization controls retain manual counts.
One-owner data restricts admission and never substitutes for ordinary checking.
Variant/transition closure tests are metadata-only; fresh provider, Reference,
native and normal edit gates remain pending at this implementation checkpoint.
Both specs are updated. Core's existing instructions/ABI suffice, so this Source
change needs no Core implementation or interface-lock change. Jeff's separate
contract109 method/package revision and its reviewed Core boundary are preserved.

## 0.1-draft.98 / contract 109 — nominal receiver implementations

Core lets a nominal type’s defining module bind a generic method implementation
for its remaining type arguments. An exact tuple takes precedence. The reached
implementation supplies the key, ordering and resource requirements. The
declaration query exposes receiver types and declared bounds while keeping
implementation names private. Source and prebuilt packages share this rule.
Surface providers can consume it through their existing Core boundary.
Changing the selected body’s declared bounds or inferred duties revalidates warm
package consumers. The public package interface hides private binding targets.
VC-004 and VC-007 cover custody and composition of resource duties.
VC-012 covers the public declaration.
[Qualification and replay](../../core/bench/static-methods/qualification.md).

## 0.1-draft.97 / contract 108 — separate pattern helpers and scopes

S-OUTCOME-007 admits unmarked scalar-pattern helpers alongside other functions
using resource scopes. Same-function mixing, including unused or nested syntax,
still rejects S_SCOPE. Owning and VariantCall patterns retain their exclusions.
Preserve qualified raw helpers before private preparation, then recheck the whole
program normally. A cumulative 8192-node raw snapshot preflight precedes any
clone; final scope expansion charges privately normalized helper nodes against
its existing shared 8192 limit. Ordinary custody and pattern budgets remain.

The independent twenty-case packet was frozen at `bae5e3e6d`. Its C01 explicitly
adopts the historical unrelated-function example without editing the old refusal
or receipts. Forty-eight affected Source tests pass normally and under optimized
Python; all 1,861 Python regressions pass. The normal composition replay at
`7c1d1be3e` now passes 809 actors, 102 Reference/204 native observations and all
52 output retirements. Independent saved reading, nine corruptions per reader
mode and all 2287 restored runtime members pass. The first preflight receiver
failure is preserved. The separate followup at `28c6c4f13` passes 157 optimized
product commands and 58 CLI/edit commands per Python mode. At `ce8f67934`, the
module/actual-edited-file run adds ten Reference/14 native observations and six
retirements. Complete product correspondence reuses historical runtime; it is
not fresh optimized native execution. These evidence updates retain draft.97 /
contract108 and change no language admission. Both references were reviewed;
Core's existing companion rule
and composition link remain compatible without an editorial Core-source change:
Core already supplies the required operations, slots, guards, custody
and word ABI. No Core implementation or source-lock refresh is needed. No cost,
performance, broader resource capability or native theorem follows.

## 0.1-draft.96 / contract 107 — standalone count and byte roots

S-ITER-001/S-LIBRARY-003 now admit one complete standalone owner-free parsed
module combining count loops and existing incoming read-only Bytes. Captured
bounds, immutable Binding indices, dedicated latches and all window/payload
checks remain. Complete-graph scans preserve unused invalid declarations;
Words, imports, resource/host/projection mixtures and escaping views stay refused.
The original unused-Bytes-helper refusal is retained with an explicit adoption;
all other historical packets keep their bytes and pins.

This is a Source admission change. Source-only tests precede the separate
real-tool/runtime gate at `4b67137d0`: 345 commands, 28 Reference and 168 native
observations, with all 39 binaries retired. Seven small manual histories, twenty
reused/informed record histories and a calibrated raw leaf remain distinct;
identical emitted products execute once. Normal context/edit and source-cost
gates remain open. Core VC-005 already supplies the required word/call/window
semantics and host ABI. Its implementation and reviewed source lock remain
unchanged; companion HTML/appendices regenerate from this shared edition.
Neither document parity nor synthetic provider tests establish native correctness,
new resource/lifetime capability or the minimum token-efficiency gate.

## 0.1-draft.95 - counted closed-instance composition

Contract 106 extends development S-ITER-002 with the existing S-LIBRARY-002
closed word-instance binding. One standalone private Source family, exact
continuing owner custody, scalar snapshots and Source-visible acquisition
restrictions remain unchanged. Explicit owner families with raw failure-scope
markers reject before expansion, including through the direct internal probe.
Scalar-only targets do not exclude ordinary R2 scopes. The separate preregistered
R3 map adopts X1/X3/X4 while preserving their original R1 answers and receipts.

Both references were reviewed. Existing Core calls, closed owner types, occupancy,
word transport and consuming finalizers suffice; no Core implementation, ABI or
source-lock refresh is needed. Full Python regression passed 1,799 tests before
one additional informed false-ban test; 28 focused optimized tests pass. The separately pinned finite R3 gate now
passes 142 Reference / 426 native observations, eight admitted wrong-Core
controls and 62 normal tool actors per Python mode. An exact edited-client
reuse adds two Reference / six native observations per mode. The first receiver
inventory failure stays separate. Its 2,486-member release standard-restores all
9,286,567 bytes/modes; independent offline audits reject 14 corruptions per mode.
No token, performance, size, native theorem or broader resource claim follows.

## 0.1-draft.94 - bounded count and failure-scope composition

Contract 105 implements the development R2 intersection of S-ITER-002 and
S-OWNER-012: one standalone ordinary private resource family, at most one live
Source owner and marked acquisition outside every active loop. Ordinary
keep/replace causes, selected payload guards, explicit success consumption,
exact continuing custody and separate trap cleanup remain unchanged. Raw markers
cannot survive planning; count-body marker refusals locate the authored `using`.
No-count scopes keep their legacy profile, while complete count/resource
preflight forwards the normal profile through preparation and final rechecking.

The unchanged Core control flow, calls, masks, word ABI and provider grants
already express this composition. Both specifications were reviewed; no Core
implementation change is needed for R2. Count-tail sharing, new
lossless error mappers, flow-sensitive tool facts and broader profiles are not
included. The 226-actor closed baseline and separately pinned transport/raw
prerequisites remain distinct. Candidate admission passes 322 actors; the
separate 39-history runtime passes 1,358 actors, 156 Reference/468 native
observations and 144 grant denials/retirements at Source `43280` / actual Core `b985`.
Its saved reader and 13 corruption groups pass normally and under optimized
Python. Normal tools pass 90 actors at `8d9a`; the separate informed Ok7 follow-through
passes 44 actors at `da740`, including two Reference/six native observations. Each compact
summary preserves exact producing pins and release restores. Three old refusal offers have an additive preregistered
adoption record, preserving their original source and historical answers.
This admission extension establishes no token, performance, size or proof gain.

The normal merge at `600e35227` preserves upstream `561bf1c03` and all Surface
commits. Incoming `aafe65571` changes only private disjoint-copy/workspace
implementation and its guard-page regression; source grammar, checked masks,
Surface snapshots and public transport remain compatible. Six Core targets
were built at the merge. Fresh copy/scan bounds, workspace, copied-owner,
bounds-invalidation and host/Rust-FFI checks pass separately. The interface
review advances for this internal change; old R2 backend pins remain unchanged.

The subsequent normal merge `05ad2fed8` preserves the package compiler,
incremental libraries, optional effect summaries and portable editor grammar
from upstream `884d683c4`. Packages remain a separate trusted compiler-product
profile; ordinary Surface library admission still requires source. Seven Core
targets, the theorem audit and seven package/ordinary-call checks pass. At
Source `0bb7d3918`, a separate replay of nine existing R2 histories passes
434 actors, 36 Reference/108 native observations and 60 exact grant denials.
It checks Result2 transport, style-specific input snapshots and physical cleanup
without changing the historical 39-case qualification. A location-only package
edit refreshes both access remarks from line 4 to 5 while reusing occupancy
admission and preserving 24 native observations. No semantic revision, cache
defect, Surface package-publishing support or performance gain follows.

The subsequent merge `540c6c0c6` preserves the private-helper grouping handoff
through `8d184e640`. Package placement groups eligible single-caller private
workers and preserves shared/archive definitions. `objectCalls` and
`archiveWorkers` are correctness-relevant native closure/ownership inputs,
separate from optional effects. Seven targets and eight focused checks pass
at the merged build. Source `0b3fd1b74` adds a separate four-history client
smoke: 83 actors, eight Reference/24 native observations, both emitters,
six grant denials and six retired binaries. It checks the frozen Source53
program, not public custody facts or edited-client behavior. The internal
collector has its own `a806eb032` Source-only qualification and 1,728 Python
tests; no public context/basis contract changes here. Both references retain
D94/C105 because grammar, admission, custody and public transport are unchanged.

## 0.1-draft.93 - integrated unit-latch and native-host contracts

Contract104 records the implemented Surface For lowering and its exact limits.
A reached strict header, fresh guarded captured bound, immutable induction
Binding, distinct homes and isolated scalar calls justify only the dedicated
unit latch's post-increment guard omission. Keep every entry, evaluated endpoint,
arithmetic/conversion, provider/selected-finalizer guard and trap restoration.
Copied/shadowed values and while loops gain no range fact. Numeric admission,
syntax, public masks, grants and custody rules stay unchanged.

Two Lean4.19/Init arithmetic lemmas have empty axiom footprints. They do not
prove the frontend premises or C/native correspondence. Core remains wrapping
word arithmetic, with no implementation/ABI change; reviewed Core d849 remains
applicable. Both references retain all VC/SF/RP IDs and SSH. The generated-line
budget remains8192; smaller products may avoid that limit. Fixed Reference
fuel is instruction-sensitive, so arbitrary equal-fuel behavior is not claimed.

Independent fixtures352 precede optimization; the guarded Sourcec95 baseline
passes432actors,50 Reference and150 native observations with96 retired binaries.
An independent restriction checker classifies35 guards across32 baseline
products and rejects eight synthetic incorrect edits. Its synthetic after-text
is not an optimized compiler result. The actual candidate at7f86 passes432
actors,50 Reference/150 native observations and exact32-product/35-guard
restriction. A fresh owner regression at4755 passes528 actors,112 Reference/336
native observations and12 grant denials. Their actual Core build remainsd849;
these original local draft92 receipts retain their pins. The combined draft93
also preserves the published draft92 native host-storage/text contracts below;
new Core integration has separate qualification. No token, compile-time, native speed or size gain
is inferred; the separate complete-source diagnostic still misses minimum2x.

Generated Rust host bindings now reserve `INLINE_TEXT`: a record with that
canonical name uses associated type
`ViveEsc_73_78_76_73_78_69_95_84_69_88_84`, even without a string comparison.
Regenerate the binding and update the corresponding Rust implementation.
Canonical Core names and ordinary field-accessor spellings are unchanged.
Surface scalar, borrowed-byte and original-object host inputs keep their
contracts; no Surface syntax or provider-grant change accompanies this migration.

## 0.1-draft.92 — checked native host storage

Contract 103 records the lifetime of persistent checked slot stores and the caller-owned workspace for private input snapshots. Rust exports can select fixed-size reads for bounded host text. Surface keeps its existing scalar and borrowed export interfaces.

## 0.1-draft.91 - native wrapper namespace and integrated Core review

Contract102 records the runtime namespace tightening introduced by Core's
copied-owner frame optimization: banked/copied-owner C exports reject
`vive_allocation_policy`, now a runtime global. A wrapper using that C symbol
must select another `vive_` name; its Core procedure name need not change.
The paired references distinguish this native target rule from Surface procedure
names and foreign-module grants. Two explicit C-host conformance fixtures check
the reserved rejection and an ordinary accepted spelling.

Reviewed Core `d849cd99a4ea858dd157f01205877370f6e8599e` integrates the affine
extent, competing-entry, word-preflight and copied-owner runtime changes.
The ordinary word/view signatures, `val` facts, resource custody, refusal
publication and Surface grammar stay compatible. Sequential library/tool builds,
loop-fact units, copied-owner memory/exports and bounds/invalidation controls pass.
A separate current-Core Surface smoke passes168 native O2 observations over the
56 frozen histories with12 grant refusals and six retired builds. These are
selected checks, not a new native-refinement theorem or performance result.

The complete historical source-cost replay remains at Source `5547f9ec7` and
actual Core build `a60355743`, with763 commands,168 Reference and504 native
observations. Its first failed retirement prefix and later informed controls
retain separate receipts; refreshing this interface review does not relabel
their builds. No source/token count, minimum2x, broad resources/concurrency,
new owning-host Source connector or deployment parity is inferred.

## 0.1-draft.90 - synchronous owner custody in count loops

Contract 101 adds S-ITER-002 over the existing count AST and owner connector.
One standalone ordinary private resource family may have zero or one live Source
owner. Continuing endpoints/backedges/break/continue retain exact Binding tuples;
terminal returns follow the function contract and leave zero-trip cleanup intact.
Active-loop checks cover transitive Source acquirers even with empty custody;
count preheaders inherit their enclosing context and while conditions are active.
Provider purity and internal allocation are separate from that Source analysis.

Whole-graph parsed authority precedes special dispatch and projection expansion.
R2 stays closed. Pending/operation mixtures now report `S_OPERATION`, host/span
mixtures `S_VIEW`, and eligible programs reach ordinary type/name/custody checks.
The original scalar-only M1 negative becomes a safe admission with its checked
provider; omitting that provider reports `S_LIBRARY`. Preserve the old packet and
receipts. Diagnostic consumers must handle these refined categories instead of
classifying every owner/count source as `S_RESOURCE`. Older accepted scalar and
non-count owner profiles remain compatible. Scalar explicit targets and resolved
imported `core` aliases retain their existing behavior.

Both references retain all VC/SF/RP guarantees, including SSH. Core instructions,
implementation, word ABI and reviewed source pin are unchanged. The independent
75-history/45-refusal packet and separate representation admission control precede
code. Twelve old while/provider/API controls pass 48 actors / 203 Git operations.
The committed finite replay now passes at Source `df1622d50` / actual Core
`a60355743`: 300 client Reference plus three adapter observations, 900 native
observations, 108 retired builds and 45 refusals. Independent normal/optimized
audits reject 23 corruptions each. Separate informed alias/immediate-guard,
admitted-counterfeit and normal edit/context/freshness replays pass at their own
recorded pins. [Exact scope and linked evidence](../research/results/surface-count-resource/runtime-summary.json)
This is an editorial evidence update within D90/C101: grammar, custody, Core
instructions/ABI and reviewed source are unchanged. Broader resource/SSH, R2,
concurrency, native refinement, complete agent costs and performance stay open.

## 0.1-draft.89 - borrowed variant payloads and copyable elements

Contract 100 covers shared `case` and `match` in VC-003 and VC-005. A hit
borrows each payload from the input variant. Both exits retain the input.
VC-007 applies the element's static permissions to `dup` through a reference
and to bulk buffer operations. Appending copies into vacant storage. Replacing
initialized elements also requires permission to forget the old values.

Use `vector_copy_from`, `vector_copy_within` and `vector_extend_copy_within`
for every eligible element type. Replace the former word/float-specific names
at the call site. Type arguments can be inferred from the vector.

Surface retains its ordinary outcome masks, declaration visibility and host
ABI. A Core provider can use these operations internally. Surface has no
borrowed-variant payload connector.

Evidence follow-up: the unchanged S-ITER-001 contract now has a separate
Source `9c49a7393` / actual Core `0e10d74fa` replay: 60 frozen histories,
240 Reference / 480 native observations, 80 Rust builds and 37 refusals.
All 80 binaries were retired. The earlier Source `376cc4d51` / Core `179578946`
receipt and first failures remain separate. The explicit 16 MiB compiler-thread
stack setting is part of both successful envelopes; default-stack compilation,
resource composition, native refinement and efficiency gates remain open.
Both references now link the finite scope. This is an evidence update with no
new grammar, custody rule, ABI, Core implementation or contract revision.

## 0.1-draft.88 - checked serial count iteration

Contract 99 adds S-ITER-001: `for i in 0..endpoint { body }` captures and guards
its endpoint once, infers one exact zero-based nominal domain using ordinary
constraints, checks an immutable lexical index and advances fallthrough or
continue through a dedicated latch. Break/return bypass advancement. The
singleton zero domain is valid without manufacturing Source literal one.
Zero-trip bodies remain fully checked; existing budgets and conservative
return analysis apply. No machine integer default or implicit domain conversion
is introduced. Existing supported source needs no migration.

VC-002, VC-015 and VC-019 retain existing Core slot/control/arithmetic admission
and ABI. Reviewed Core `399b92509` and its source inventory remain unchanged;
Core implementation has not changed. The first profile refuses whole-graph
failure-scope, resource and builtin Bytes/Words mixtures before specialized
dispatch. Read-only-host count comparisons imply no host bounds or stability.
Candidate sequence iteration remains separate and unimplemented. Preserve all
VC/SF/RP mappings, including SSH and the broader typed concurrency/resource plan.

Independent scalar/host/refusal contracts were frozen at `d577ad32a`; the
explicit `5786c00c5` fixture correction preserves the first unsupported-division
preflight and defers its three runtime predictions. Corrected existing-while
controls pass 21 Source/API commands. Reference/native, source costs, observable
effectful endpoint counts and whole-agent qualification remain pending at this
initial implementation checkpoint.

## 0.1-draft.87 - private checked host projection groups

Contract 98 adds S-CATALOG-001 beside the existing host-input rule. Contextual
`core {name,...}->Outcome;` selects a nonempty list of exact private bindings
from the current checked provider. Each selected procedure has one retained
`val` host-record input and one fresh success-only word output. The explicit
Source Ok/Err contract, numeric or Bool payload guards, nominal identities,
private visibility and complete host schema remain checked. Public groups,
member aliases, generic selection, scalar inputs and error payloads are outside
this bounded trial. Expansion runs afresh before graph/direct host preflight;
context preserves its declaration origin without creating an editable body.

Existing supported source needs no migration. `core` remains contextual, and
ordinary functions/domains with that name and existing explicit Core targets
retain their meaning. The canonical grammar excludes `pub` groups structurally.
VC-012 records the checked declaration boundary; VC-014's pending traversal
connector is unchanged. All existing VC/SF/RP mappings and SSH remain intact.

Core is compatible through its existing checked declarations, host calls,
outcome masks and guarded word results. No Core instruction, code, ABI, grant,
theorem or source-review update is required; reviewed revision
`399b925093b9a9c90461153f3d9a88c225d51051` remains unchanged. Metadata does not
establish getter meaning, purity or coherent host snapshots.

The independent packet at `9bdabd7ed6c9713dd8d4bb913df891afc35eacac` precedes
implementation and separates literal histories, Source controls, synthetic
metadata refusals and freshness obligations. Its own matching-source/Core-tools
replay at `7856338a35da40cf8fd55fe1b848b29c2759f520` passes 373 actors and
1,545 guards: 52 Reference/104 native observations in 28 admitted units, with
56 Rust builds over both declaration forms. All outputs were retired, reclaiming
208,994,304 allocated bytes. The two frozen public-tool histories also pass
21 actors/125 guards at Source `a329020d1` and actual Core build `e69828444`,
with stale-comment and unreachable-import refusals separated from execution.
A fresh G/E/K control trial at Source `eff5a75c2` / actual Core `22e66a487` passes
115 Reference/230 native observations over 23 histories; all eighty Rust outputs
are retired. Exact source counts after three bound receipts are group 157/159
root and 1,093/1,096 complete versus Core 251/252 and 1,187/1,189. Independent
raw/count audits agree; this small job misses 2× and does not replace the older
negative full-ordering scope. Broader editor/context and whole-agent gates remain
open; earlier host/ablation receipts are not relabeled as new qualification. [Receipt guide](../../surface/tests/projection-catalog/README.md)

## 0.1-draft.86 - bounded refutable scalar bindings

Contract 97 adds S-OUTCOME-007: a flat selected payload pattern and an explicit
terminal else block. Bindings enter the enclosing scope only on selection;
prebinding scope, exact nominal payloads, produced-alternative guards and ambient
custody remain checked. Fresh raw fallback clones are bounded before allocation.
The first trial excludes owners, VariantCall carriers and graph-wide composition
with failure-scope statements. Existing supported source requires no migration;
ordinary bindings and exact-error Result propagation retain their meaning.

Core remains compatible through existing match/call/tag/guard operations and
word exports. Its implementation, reviewed revision and ABI do not change.
The frozen source/refusal packet precedes implementation; two original resource
setup failures and their explicit provider/finalizer correction remain separate.
The committed-source scalar replay passes 172 Reference/344 native observations
on the 43 frozen literals. All 28 refusals and four admission controls agree;
four provider checks are separately repeated under complete fixture guards.
Final Python regressions pass 1459 tests. Malformed-provider, observable call-count,
complete tool/edit freshness and fair-cost qualification remain open.


## 0.1-draft.85 - scalar preservation through immutable host reads

Contract 96 makes Core scalar-input admission precise through host field/get
and text-equality helpers. A destination-only footprint on both ordinary edges
is justified by the existing host-frame theorem and threaded through the
reference slot-preservation proof. Repeated/literal inputs still require the
checked certificate; actual non-val writes remain excluded. Private val-copy
edits are separately valid. The frozen focused corpus precedes the repair.

Surface grammar, value snapshots, numeric domains, payload guards, host schema,
public ABI and grants are compatible without migration. Both references review
VC-002 and the linked typed-storage rule; no new Surface connector or native
proof follows. Targeted proof build and exact standard-axiom reports pass;
the focused first executable run now passes 18 Reference histories, four named
admissions and eight writeback refusals. Existing scalar native C regressions
also pass after two separately recorded stale-fixture repairs; original
behavior literals remain unchanged. Existing copy-permission rules, not a
retired word-only diagnostic, govern non-word val inputs. Safe Rust ordering
qualification remains pending. Keep those
results separate from the Lean4.35 Turing model.

The separate host misuse receipt at d45087c8b / actual tools b24eac0b4 passes
24 exact Source binding/publication refusals, eight Core admissions/eight
snapshots and one direct-Core full-word Reference ordinary error. Both this
error and the earlier Source entry trap publish false/[] with null fault;
retained code paths establish their different causes, not a new getter trace.
Broader wrong-policy and complete matched cost gates stay open.

## 0.1-draft.84 - bounded explicit Source host inputs

Editorial grammar repair: the canonical type production now includes contextual
`host Record`, matching the already specified S-LIBRARY-005 form and development
parser. Existing domains/functions/import qualifiers named `host` remain valid.
This changes no Source checker, Core behavior, ABI or contract revision. Syntax
recognition remains separate from the profile's lifetime/admission restrictions.

Evidence update: the first guarded Source runtime replay at `3ab059929` now
passes 74 frozen Source-case/input histories across both emission styles,
yielding 148 Reference and 296 native observations on matching tools `69b1e55aa`.
Subsequent bounded gates now pass eight target product-preservation controls,
six stale/two invalid edit refusals and separate admitted ABI/behavior mutations.
The editor campaign adds 24 Reference/48 native observations; mutations add
14 Reference/14 O3 native observations. Their exact receipts preserve the first
editor import-preflight failure and its fixture-only correction. Source-authored
ordering, backend-extension leads and complete costs remain open. Four admitted
cases still have admission-only evidence. A later Source-owned ordering client
passes its first 36 histories through 72 Reference/144 native observations;
the two requested modes generate identical Rust. Its six indexed wrappers pass
16 literals and one separate Count entry boundary through 34 Reference/68 native
observations. Fourteen diagnostic providers pass selected domains/short circuits
and ordinary errors. Six asymmetric cases and ten admitted routing mutants add
separately scored role evidence. Remaining misuse, broader wrong-policy and
complete cost cohorts remain open. These updates add finite evidence without changing
contract 95, Core implementation/ABI or the reviewed Core pin.

Contract 95 adds S-LIBRARY-005: explicit whole `view input:host Record` inputs,
checked public transitive schema identity, exact retained provider bindings,
closed API/context metadata and both callable Core emission strategies. The
first profile excludes host storage/escape, implicit inputs, repeated actual
roots, builtin byte/word/resource mixtures, generic aliases and standalone or
grouped C targets. Existing scalar/byte/word contracts and raw-control refusal
codes remain unchanged; no existing supported program needs migration.

Core's companion remains compatible without implementation or ABI changes:
checked host records, public schema visibility, retained val inputs and selected
native admission already supply the required boundary. The reviewed Core pin
remains `9ef5f6d47`. At the frontend checkpoint, guarded
Source/Reference/Rust replay, editor and target qualification were pending;
the evidence update above records the subsequent bounded runtime replay.
Earlier Core-only controls and the preimplementation Source baseline do not
establish that new qualification.

## 0.1-draft.83 - checked host declaration identity

Editorial implementation note: the Source parser now represents explicit host
type references behind unsupported checking/module gates. The preimplementation
check/API baseline and parser preparation add no admitted Source program or ABI.
Core remains compatible and unchanged since the reviewed query-only patch;
contract94 and the broader Source grammar candidate retain their meanings.

Contract94 extends VC-012's query metadata with optional `hostView: true` on
actual borrowed host declarations, including empty and unused schemas. Ordinary,
resource and opaque host-owned rows keep their previous JSON. Both references
preserve existing fields, order, visibility and `constructible` semantics;
the marker grants no construction or execution authority. Missing old-tool
metadata cannot authorize a new host connector.

This is a backwards-compatible metadata addition. Existing Source, checking,
storage, native ABI and runtime behavior need no migration. Broader Surface
host admission remains pending. Direct interpreted-query replays refresh both
the compiled projection and its `ToJson` wrapper so stale compiler metadata is
never treated as a valid alternative classification. The independent controls
retain the pre-patch baseline, candidate and all failed authoring/setup attempts.

## 0.1-draft.82 - field places, variants and checked byte windows

Core checks field occupancy and last-use loans on each edge. Named variants support immediate dispatch and stored ownership. Structural copy and forget duties participate in generic inference. Byte windows can return with their backing and retain proven extents. Surface binds visible provider cases, including owning payloads, through its existing normal tools.

Collection callers can match `btree_set_replace` and `map_entry` directly. Replace calls to the former B-tree flag decoder with an exhaustive match. Exported scalar and read-only word-span contracts retain their established signatures. [Core examples](../../core/tests/integration/place_values/) · [Surface examples](../../surface/tests/libraries/variant-results/)

## 0.1-draft.81 - read-only word-span development connector

S-LIBRARY-004 adds explicit unshadowed `view input:Words` to the local normal
checker/lowerer. The first profile forwards one whole raw Core span per function,
excludes builtin Bytes/Words mixtures across the checked Source graph and keeps
all nominal identities and old API fingerprints. Source scalar domains still
stop at `2**32-1`; raw unsigned-64 input contents imply no narrower element
promise or scan. Active output guards, including ignored error fields, remain.

Both references advance to contract92. Existing Core span admission, host ABI,
word limits, publication and proof boundaries are unchanged. Core-only controls
precede the Source candidate; the explicit error-host observation correction
preserves original tapes. The [bounded qualification](../../surface/tests/libraries/word-spans/README.md)
now passes actual Source→Core→Reference/native, host, editor/freshness and
admitted-counterexample gates on integrated shared-borrow Core. Each receipt
retains its source/tool pin and earlier failures. No Core operation/ABI change,
native theorem, production syntax freeze or efficiency result is implied.

## 0.1-draft.80 - call-local windows in Source helpers

S-LIBRARY-003 extends normal Source's existing half-open window arguments to
acyclic Source helpers. Immediate-parent bounds, nested restoration, argument
order, selected payload guards and false-output publication remain mandatory.
Reachable helper-window callers use checked Core procedures in both requested
emission routes. Unaffected entries retain their existing lowering.

Both references advance to contract91. Core's existing VC-005 call-window
admission, frame restoration, ABI and trust boundaries are unchanged; its
companion text records that compatibility review. Raw/internal byte profiles
remain closed. The explicit helper-window adoption record preserves both
historical normal refusals and their original fixtures. The bounded
[full-flow qualification](../../surface/tests/libraries/borrowed-bytes/helpers/README.md)
now records Reference/native values and effects, admitted wrong translations,
imports, editors and freshness. Physical storage combinations have separate
admission-only evidence; broader resource/native correctness remains open.

## 0.1-draft.79 - inferred Core requirements

VC-007 and VC-019 admit unannotated generic operations when their concrete callers satisfy the inferred duties. Declarations expose those duties and distinguish an ordinary default from an exact binding. Existing explicit bounds still constrain all callers. VC-008 identifies a refused shared element independently of worker mobility. Surface scalar-0 supplies concrete calls through the same ABI.

## 0.1-draft.77 - contextual byte-window positions

S-LIBRARY-003 admits exact literal endpoints in normal Source without assigning
them an application domain or default numeric type. Nonliteral expressions keep
their ordinary inference, intermediate guards and scalar arithmetic budget.
Representability rejects before emission; logical window checks remain at their
evaluation point, before later argument effects. The explicit
`untyped-window-bounds` supersession preserves its historical refusal receipts
and the raw/internal control. Existing admitted behavior is preserved.

Both references advance to contract88. The Core companion records why its
existing word/window rules, admission, ownership and host ABI remain compatible;
no Core implementation or theorem change, or source-lock refresh, is implied.
Independent preimplementation Source/Core baselines are qualified at their
recorded pins. Fresh integrated qualification at `9a6597e58` passes all 41 Source
cases/58 emitted admissions, 118 Reference/708 native Source observations,
independent manual Core histories, six admitted mutants and normal tool/edit
and zero-word ABI controls. Complete receipts are linked in the
[qualification guide](../../surface/tests/libraries/borrowed-bytes/syntax/POSITIONS.md#qualified-normal-source-extension).
Source-only brevity establishes no whole-agent token, speed or deployment result.

Integration preserves Core's native loader/trust paragraph, typed assembly
capability and source review at `129dfc3d5861d93250c23387cac63a4d62cec6d9`.
VC-013's companion statement distinguishes that optional Core capability from
the existing Surface connector. The assembly and module-selection evidence
retains its own issuer; no Source instruction or trust-grant syntax is added.

## Checked loop planning

Core selects loop schedules on the checked procedure graph. The VC-016 reference describes guarded bounds evidence, the original checked continuation after a group refusal, and observable exits from a reordered region. Surface emits the same checked calls, windows and outcome bindings. Both layers continue to use edition `0.1-draft.76` and contract revision 87. The Core source appendix links retired implementation files at the recorded review revision.

## Checked word SSA

Core represents words, Booleans, octets and floating-point scalars by definition and uses block arguments at control-flow joins. The public source, VC-002 and VC-005 call bindings, success and refusal results, custody, and host ABI retain the same semantics. Surface continues to emit the same Core source. The paired edition and contract revision therefore stay at 0.1-draft.76 and 87.

## 0.1-draft.76 - procedure frames and calls

VC-002 and VC-005 define the same operand binding for data and protocol procedures. Ordinary calls can reorder named locations, mutate a private by-value copy and pass owners, borrowed windows or grants through nested calls. The host signature selects a scalar result or a service report. A closed scalar main can request a full report with `--observe`. Surface continues to emit its declared word and byte-view interfaces.

Core native lowering specializes each procedure’s frame before C emission. The same worker implementation serves closed services and callable host ABIs. Copied-word-buffer exports link the Core runtime. Surface’s scalar and byte bindings retain their existing argument and result conventions, so the paired language contracts keep revision 87.

Trusted foreign provider bodies take their parameter names and types from the same lowered worker prototype. The C87 argument, grant and outcome rules cover this binding. The reviewed inventory includes the prototype renderer and its provider-name collision fixture.

## 0.1-draft.75 - linked Core procedures

VC-002 admits partitioned and typed-slot declarations in one module graph. A caller can use a word-only leaf in either frame convention when its entry, both exits and operations are representable. Visibility and host grants still belong to the authored declaration. Surface syntax and host ABIs retain their existing contracts. The mixed-call integration checks both call directions, both C ABIs, refusal and private visibility.

## 0.1-draft.74 - bounded read-only Source byte inputs

S-LIBRARY-003 adds one explicit synchronous incoming `view input:Bytes`, whole-root
Source helper forwarding, checked private Core prototypes and call-local
half-open windows. Source availability no longer requires a dummy provider;
binding still requires Core's checked declaration. Declared domain/sum/resource
identities named `Bytes` take precedence. Only APIs exposing an actual builtin
view receive the read-only profile and access metadata.

Normal CLI/context/edit routes share one selection. Both editors parse window
bodies before ordinary checking; invalid aliases remain rejected. Raw controls
stay closed. Standalone byte entries and current pure export groups reject.
The [frozen normal tool/host gates](../../surface/tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md)
pass at their recorded normal-profile revisions: 286 tool commands, 414 host
commands, 46 original/edited runtime artifacts with 9,266 Reference / 28,734
native observations, and 118 declaration-neighbor commands. All 1,072 Python
tests and the affected Core conformance suite pass. Earlier 216 Reference /
1,296 native candidate observations keep their private-profile pins; they are
not relabeled as normal tool qualification.

The shared contract advances to85. Existing accepted scalar/value/owner clients
need no migration. Both references were reviewed against VC-002/003/005/007/011/
012/013/015/018/019/020. Core already defines the required view/call/preflight/
publication/grant rules, so its implementation, ABI, host permissions, reviewed
source pin and theorem boundaries remain unchanged. Trusted provider/host promises
and general resource/concurrency/returned-loan connectors remain separate.

## Editorial - internal byte-window outcome lowering

The internal Surface byte experiment now preserves the existing distinction
between before-entry window refusal and an ordinary provider `Err` with scalar
payloads. A bounded private adapter calls the provider with a named whole byte
descriptor and returns either ordinary outcome through success-only carriers.
The caller retains snapshots and guards every active payload, even when ignored.
Normal byte admission remains closed; this is not a new source profile.

Both companion references were reviewed against VC-002/003/005/013. Core already
defines the preflight inventory and direct success-only body rule; its authored
rules, implementation, ABI and grants require no change. Draft.73/contract84 and
the reviewed Core source pin remain unchanged. Both HTML editions are rebuilt.
The [independent qualification](../../surface/tests/libraries/borrowed-bytes/window-outcomes/README.md)
retains 225 Reference / 1,350 native observations plus 18/108 observations of two
admitted wrong controls, with exact distinct freezes and tool/source pins. This
establishes no native-refinement theorem or performance improvement.

The later explicit private Source-profile candidate recognizes actual read-only
inputs independently of provider selection, preserves declared `Bytes` types
and carries checked bindings through bounded modules. Its 216 Reference /
1,296 native observations and 48 exact legacy-product comparisons remain private
profile evidence; normal defaults stay closed. Core's existing byte/call/host
rules need no changes. This is editorial tracking within draft.73/contract84,
not a normal Source admission or a new target/grant.


## 0.1-draft.73 - bounded named word-library outcomes

S-LIBRARY-001 adds private explicit named `Ok`/`Err` results with zero to three
scalar fields on each exit to normal Source checking, API/context tools,
provider-bound edits and inline/shared callable emission. Exact field counts,
Core declaration order, Source tag order and inactive zero padding are explicit.
Named fields require actual words; existing scalar Result singleton
reconstruction is preserved. Repeated inputs use independent value snapshots,
and ignored or zero-input calls retain execution and payload checks. Core
refusal, Fault, Source traps and native publication keep their distinct contracts.

The shared contract advances to 84 for this additive Source admission. Existing
accepted scalar clients require no migration. Both references and mappings cover
VC-003/007/011/012/013/015/018/019/020. Core implementation source is unchanged
from the reviewed interface, so its existing source-review pin is retained.
No Core instruction, ABI, foreign grant, host profile or theorem is widened.

The [qualification](../../surface/tests/libraries/multi-output/admission/CANDIDATE.md)
retains 916 artifacts and 13,696 Reference / 41,088 native observations through
actual normal tools, plus 96 separately granted foreign-host observations. It
also retains 42 dependency/edit cases, 16 wrong/no-grant refusals, 84 malformed
normal-tool refusals and twelve legacy singleton refusals. All receipts retain
their actual distinct source/tool pins, original frozen expectations and explicit
fixture corrections. Closed baselines and failed receiver runs retain their
own historical meaning. The 576 wide raw-Source cases remain deferred. Borrowed
bytes, general resources/concurrency, a native-refinement proof, whole-agent
minimum token efficiency and application deployment comparisons remain open.

## 0.1-draft.72 - bounded standalone Surface failure-cleanup loops

Contract 83 extends S-OWNER-012 to standalone private synchronous modules.
A loop-bearing marked function has one acquisition outside every loop, no
incoming owner and an exact scalar Result error contract. Continuing edges
preserve loop-entry custody. Both policies retain ordinary zero errors and
domain guards; success still consumes explicitly. Imported marked loops,
public resources, pending duties and private units remain excluded.

Existing source needs no migration. Existing non-loop and unmarked-loop
products, private probe defaults, budgets and callable transport stay unchanged.
Core's companion remains compatible: the translation uses existing control
flow and both-exit signatures, with unchanged foreign grants and native trust
boundaries. Core implementation sources are identical to the reviewed C82
interface, so its source-review pin is retained rather than relabeled.

The [finite qualification](../../surface/tests/resources/failure-scope/loops/admission/README.md)
retains 116 Reference/348 native normal observations, 80/240 fresh explicit
controls and 12/36 admitted wrong-program observations. Actual public tools,
provider-bound edits and foreign grant refusals pass their independent gates.
All eight matched artifacts have no text regression; complete ELF files remain
16,336 bytes. This is no general protocol, async, termination, native-refinement,
whole-agent token or application-size claim. Both HTML references are regenerated.

## 0.1-draft.71 - foreign record results and shared immutable worker inputs

An ordinary C provider can return a fresh word record on success. Its private
staging storage can be partially written on refusal. Batch compilation rejects
incompatible provider declarations and a provider name that collides with any
public root. The example and its refused counterpart exercise the two exit
inventories. [Core example](../../core/spec/examples/foreign-record-result.vive)

Joined workers may repeat an incoming immutable bytes descriptor. The checked
captures remain separate, and mutable captures remain exclusive.
[Worker example](../../core/spec/examples/worker-shared-bytes.vive)

## 0.1-draft.70 - ordinary calls with a shared continuation

System and typed storage accept `-> label` on an ordinary call. This names
both ordinary successors. A staged scalar changes only on success. The four
new cases cover a skipped block, an explicit System frame cut, and ownership
and borrow disagreements at a join. [Examples](../../core/spec/examples/shared-call-target.vive)

## 0.1-draft.70 - optional named Surface export bundles

S-EXPORT-002 adds `emit-core-exports --bundle`: existing named roots, one ordinary
importing Core module and an optional relative `core_module` manifest/response
field. Defaults retain their earlier products and metadata shape. All entries
retain the pure profile, ordinary callable guards/outcomes and shared-helper
privacy. The existing absence/freshness/atomic-completion rules also cover the
importing module. Core VC-013 needs no semantic change: its public `export-many`
and pointer-output ABI already admit these separately rendered C units. Core
grammar, foreign grants, all 20 C80 contracts and both source languages are
unchanged. Both generated readers are rebuilt; this is a tooling addition, not
a runtime/backend implementation, a proof or an application-size claim.

## 0.1-draft.70 - bounded pure Surface export groups

Surface adds `emit-core-exports` for one to eight already admitted pure
scalar/copyable entries and bounded modules. It preserves the single-export
Core, maps, API fingerprints and callable ABI while checking the graph once.
Existing outputs refuse; stale source/retargets and invalid groups cannot publish
a completed manifest. Core providers, owners, operations and bytes remain
excluded. Core's companion grammar and all 20 C80 contracts stay compatible:
this tool emits the same separate checked Core inputs, not a new instruction,
host grant or proof. Backend admission remains an explicit later step. The
candidate passes 76 Reference / 228 native observations and 16 actual CLI refusal
cases before normal registration; normal-path qualification is recorded separately.

## 0.1-draft.70 - contract revision 80

Typed Core producers may begin their bodies with `stage results`. Fresh
success-only scalar results remain private until a successful return. Other
slots follow their existing mutation and ownership rules. The executable
example calls the same generic producer on both outcomes. Its refusal returns
a trace while the success-only words stay vacant. The second example catches
an owner moved too early for the declared refusal.
[Executable producer](../../core/spec/examples/staged-scalar-results.vive)

## 0.1-draft.70 - indexed rows and short inner trips

Native row-indexed preflight and two-trip inner-loop lowering retain the scalar
fallback, partial effects and ordinary refusal order. Arithmetic and completed-lap
lemmas cover their modeled steps; the selector, renderer and toolchain retain
the native trust boundary. The reviewed registry adds IndexedRows. Surface
grammar, source admission, custody, callable ABI, all 20 C79 contracts and all
215 correctness fixtures stay unchanged. Both maintained byte-window clients
are retained in the combined source.

## 0.1-draft.70 - concrete method traversal

The ordinary method-instance visitor now carries an erased finite successful-scan
witness. Lean derives exact enumeration from monomorphic source-entry paths,
including shared callees and cycles, and connects a reached default method to its
concrete checked disposal slots. The result requires successful traversal and
the stated source/slot premises; it proves neither termination nor native cleanup.
The unchanged span projection now lives in a dependency leaf; the public Span
facade retains all four theorems. Surface grammar, the current synchronous callable
ABI, all 20 C79 contracts and all 215 correctness fixtures remain unchanged.

## 0.1-draft.70 - contract revision 79

Typed Core calls can discard an unused success-only scalar by writing an
unbound `_` in its argument position. Each occurrence gets its own local.
Owners and values required on refusal keep their named slots. A declared
slot named `_` retains its ordinary meaning. This extends VC-003 and exercises
existing VC-004 custody checks. Both AV1 header consumers can use the same
three-result library procedure and keep only the words they need.
[Core example](../../core/spec/examples/discarded-scalar-result.vive)

## 0.1-draft.70 - contract revision 78

Surface now admits bounded failure bindings in imported modules with private
resources. Linking resolves the terminal in its declaring module before the
expanded program goes through the ordinary custody checker. Root wrappers
expose closed copyable results. The callable ABI and Core source review stay
at their recorded versions. Existing standalone programs retain their cleanup
order and error policy.

The affected mappings are VC-003, VC-004, VC-011, VC-012, VC-015, VC-018 and
VC-019. The [normal receiver](../../surface/tests/resources/failure-scope/modules/normal_check.py)
checks both query engines. The [edited-program receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-scopes/normal-edit-runtime.json)
records the root edit and both execution grades. The profile covers synchronous
ordinary failures. General asynchronous cleanup and whole-agent costs remain open.

## 0.1-draft.70 - contract revision 73

The library can lend a logical byte window from an initialized shared word slice. Nested windows retain their original source and permit reads only inside their own extent. Borrowed UTF-8 strings use these rules for literal searches in either direction and for split results anchored to the haystack. The Core and Surface grammars are unchanged. [Library rule](../../core/spec/SPEC.md#packed-word-byte-windows) · [Search and projection checks](../../core/bench/utf8-mutate/README.md)

Typed storage now distinguishes a direct callee with no ordinary refusal from a call that can fail byte-window preflight. A scoped worker can borrow a compatible incoming byte view until the join. Whole mobile captures and Surface’s independent task syntax retain their existing rules. Vive records the original cursor and terminal observations used by borrowed Rust record scans and the operand bounds used for narrower stored minima.

Core compares two initialized shared word slices without consuming either loan. The UTF-8 library uses this operation for aligned, complete words in literal prefix and suffix comparisons. Leading and trailing bytes remain bounded by the original string views. The Surface scalar connector is unchanged. [Core rule](../../core/spec/SPEC.md#shared-word-slice-equality) · [Checked word comparison](../../core/bench/utf8-mutate/word_equal.vive)

A joined procedure may now take a literal or repeat a scalar actual when both worker calls preserve the corresponding formals. Thread-start refusal leaves the caller frame untouched. The worker mobility and disjoint-argument rules still apply.

Core storage can now lend two disjoint mutable ranges of a buffer or a live child. The four endpoints are checked before either child is granted. The original parent and earlier edits survive both outcomes. The Surface reference records the lowering obligations; the scalar connector has no new spelling. The indexed row views use the same scoped loans for the full-row region and remainder. Width-typed vectors flatten by transferring their private contiguous backing. [Core rule](../../core/spec/SPEC.md#validity-and-references)

The library also validates an owning byte vector in place. Success transfers the allocation to a string. Malformed UTF-8 returns that vector together with the valid prefix and error length. Truncate, pop and clear keep the same capacity; a live view prevents the owner from being edited. These procedures use the existing private-record, synchronous-borrow and ordinary-refusal rules. [Library source](../../core/std/utf8.vive) · [Ownership and byte-validation evidence](../../core/bench/utf8-owned-bytes/README.md) The same private string now appends a type-checked Unicode scalar or a view borrowed from an independent string. The destination secures capacity before publishing the appended bytes. [Scalar and copied-window checks](../../core/bench/utf8-mutate/README.md)

An owning byte vector reserves word storage without initializing spare slots. The buffer tracks which words are live. A truncate can retain initialized words for reuse. A subsequent append overwrites that suffix before extending into spare capacity. Checked ranges and bit-vector proofs cover the two portions.

The native table listing command uses Core's existing visibility, width and initializer-refusal rules to provide build-time values for static C or Rust initializers. Surface scalar-0 keeps its existing lowering and contract.

## 0.1-draft.70 - contract revision 72

The standard library uses existing Core resource, storage, method and call rules for mutable deque and slice visitors, clone into a borrowed range, policy-based hashing and vector splicing. Chunk endpoint widths are runtime words. Splice takes a finite replacement vector. A clone visitor can read a checked sibling or a separate owner while it edits the destination. A read of an overlapping child or of the whole backing still prevents that edit. These procedures use the recorded Core/Surface interface.

Core VC-007 accepts an explicit division refusal edge with a known nonzero literal when an already populated result would make a real refusal ill-typed. Dynamic and zero divisors retain their usual failure behavior. Surface uses its existing syntax and scalar boundary. Counting modular word maps changes native loop rendering only.

Surface S-OWNER-012 admits standalone `using keep` and `using replace` bindings
through ordinary check, API, context and callable emission. Ordinary failures
settle at most two marked synchronous owners in reverse acquisition order, with
explicit error precedence and full ordinary custody rechecking. Success remains
explicit. Imported markers, pending duties, loops and retained-owner finalizer
refusals remain excluded. Existing explicit programs need no migration; the
policy-free candidate spelling remains unsupported by this development profile.

The Core companion documents the existing occupancy and Surface-domain
obligations. No Core source, instruction or ABI changes. The reviewed b69890b9
source lock and all 409 entries remain unchanged, including nested child views,
Native.Operands and cached-key notes. Historical experiment/internal-loader
records retain their actual source pins; normal CLI qualification is separate.

### Internal tooling and disposal review

The [provider-bound edit experiment](../../surface/tests/editing/provider-snapshot/README.md)
uses existing Core loading/declaration checks and Surface custody rules. It
changes neither grammar, resource meaning, callable ABI nor normal editor
admission; both paired references and the compatibility manifest remain valid.
Its atomic writer publishes one source file, not a multi-file transaction or a
claim of provider behavior preservation.

Core's `f8cba68e` disposal-demand preparation preserves the existing fixed-point
requirements, source-order diagnostics and disposal contract. The integration
review at `2247987d` and 64 unchanged emitted C products are recorded separately
from this edition's `b69890b9` source-review pin. No new public interface or
contract revision follows from that internal refactor.

### Core methods borrowing mutable children

A statically bound Core method can receive one or two lexically borrowed mutable children. The selected implementation uses the same child types and preserves both ordinary outcomes. A declaration query reports the authored formals and policy tuples. The Core library uses this rule to visit original mutable chunks from either end. Existing Surface code keeps its current spelling and lowering. [Core rule](../../core/spec/SPEC.md#static-procedure-bindings) · [Executable binding](../../core/spec/examples/storage-bound-child.vive)

### Core occupied sparse rotation

Core can rotate adjacent occupied runs on exclusive sparse storage. The deque library uses this operation to make its physical storage contiguous in place. The Surface grammar and its implemented lowering have no new operation in this revision. Existing programs need no migration. [Core operation](../../core/spec/SPEC.md#typed-records-and-storage) · [Deque qualification](../../core/bench/deque-contiguous/README.md)

## 0.1-draft.69 - contract revision 71

Core storage can split a checked mutable child again with the existing `split.call` form. Both descendants stay within the parent. A cut outside the parent refuses before callback entry. A live shared view still prevents a mutable call on the same backing. Surface scalar-0 retains its current grammar. [Core rule](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Owning endpoint examples](../../core/bench/typed-slice-loans/lexical/end_exchanges.vive)

### Core cached-key slice sorting

The ordinary Core library adds cached-key sorting and a separate entry for explicit key settlement before any resident moves. Projection, scratch-allocation and settlement refusal retain the original child order. These helpers use the existing static method, borrow and outcome rules; Core language admission, ABI and Surface grammar stay unchanged. Existing programs need no migration. [Core methods](../../core/spec/SPEC.md#static-procedure-bindings) · [Finite Rust and ownership checks](../../core/bench/slice-bound-sort/README.md)

## 0.1-draft.68 - contract revision 70

A Core storage callback can lend one mutable child’s initialized range to an ordinary shared-slice helper with `slice.view dst child`. The loan belongs to the backing buffer. End the view and its derived references before writing to either child. Existing callers keep their source and ABI. The Surface scalar connector keeps its current grammar. [Core storage rule](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Positive example](../../core/spec/examples/storage-mutable-child-view.vive)

## 0.1-draft.67 - contract revision 69

The optional Core slice comparator now returns the library-owned `Ordering` type. An external module can construct less, equal or greater through the library. Migrate a `compare_by` implementation by changing its output from `word` to `Ordering` and replacing `set order 0`, `1` or `2` with the corresponding constructor. `order_words` and `order_refs` compare two words or borrowed ordered values directly. The binding still uses ordinary type inference, and a refused comparator still leaves the result vacant. A Surface provider may keep Ordering inside its implementation. [Core rule](../../core/spec/SPEC.md#static-procedure-bindings) · [Ordering](../../core/std/ordering.vive)

## 0.1-draft.66 - contract revision 68

Core adds compile-time procedure binding for nominal policy types. A typed-storage library can express one algorithm that calls different checked, privately implemented procedures. The language checks types, custody, both exits and returned loans, then emits a direct call for each concrete instantiation. The optional `methodBindings` member of the declaration query lists the available tuples. The slice library uses this for fallible comparison of borrowed values. Existing programs and Surface provider interfaces need no migration. [Core rules](../../core/spec/SPEC.md#static-procedure-bindings) · [Slice example](../../core/std/slice_order_by.vive)

## 0.1-draft.65 - contract revision 67

Core records can own same-type children through fixed-size storage descriptors. Generic wrappers can use the same rule without a new annotation. Native recursive disposal preserves the order of field and element destruction. Its traversal allocates no memory and its stack depth is independent of the number of live descendants. Inline size cycles and unbounded specialization remain compile-time errors. Existing programs need no migration. The Surface provider interface and lowering are unchanged. [Core VC-007](../../core/spec/SPEC.md#vc-007) · [Executable child transfer](../../core/spec/examples/recursive-stored-record.vive)

## 0.1-draft.64 - contract revision 66

Core can reverse an initialized interval or one exclusive child. Each resident keeps its original ownership, and a rejected interval leaves the entire buffer intact. Existing programs need no migration. Surface providers keep their word binding interface. [Core VC-005](../../core/spec/SPEC.md#vc-005) · [Executable example](../../core/spec/examples/storage-reverse-range.vive)

## 0.1-draft.63 - contract revision 65

Core VC-005 and VC-007 allow an ordinary caller to snapshot a visible word field before transferring a record. The path works in `set`, at a checked read-only input, or as the input to a success-only scalar result. When a local record and a byte layout share a name, their qualified extent must be disambiguated. Surface programs keep their current argument syntax and lowering. [Core field reads](../../core/spec/SPEC.md#vc-007) · [Executable example](../../core/spec/examples/scalar-field-snapshot.vive)

Before draft.63, a scalar expression such as `Header.extent` always selected the layout size when a layout named `Header` was in scope. If the same name also belongs to a local record or a shared reference to one, the expression now requires disambiguation. Rename the local to keep using `Header.extent` for the layout size. To read a record’s `extent` field explicitly, use `ref.field` followed by `ref.word`.

## 0.1-draft.62 - contract revision 64

Core VC-005 and VC-007 admit two checked operations. A mutable child can swap two original residents, preserving the sibling and each resident's disposal duty. An exclusive scalar buffer can replace an initialized interval from a disjoint shared slice of the same length. Both operations check their bounds before writing. Existing source programs need no migration. Surface still exposes these operations only through its existing provider boundary. [Mutable children](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Disjoint scalar copy](../../core/spec/SPEC.md#scalar-buffer-copy-from)

## 0.1-draft.62 - contract revision 63

A private synchronous C leaf may borrow writable bytes through Core's existing `nounwind noescape` declaration. The provider receives the address and length of the checked exclusive range. A write made before refusal remains visible to the caller, and success-only scalar results are published only on success. Existing immutable providers keep their ABI. Surface keeps its current scalar connector and source grammar. [Core rule](../../core/spec/SPEC.md#foreign-byte-inputs) · [Native writer](../../core/bench/foreign/writable-view/README.md)

## 0.1-draft.62 - contract revision 62

Core VC-005 lets a private position bind one exact mutable byte descriptor. The position has exclusive access at entry, on success and on refusal. A call that takes the mutable descriptor must receive every live position retaining it. A temporary immutable reborrow can anchor a read position for that call. These rules support sorting caller-owned records in place, including moving padding with its record. Existing programs need no migration. Surface providers keep their existing word interface. Surface lowering for mutable positions remains pending. [Core VC-005](../../core/spec/SPEC.md#vc-005) · [Accepted record swap](../../core/bench/mutable-records/swap.vive) · [Rejected call](../../core/spec/examples/mutable-position-call-bypass.vive)

## Word results in ordinary Core calls

Core VC-003 and VC-007 let a caller pass a word by value and name the destination for its successful result in one argument. The parser emits the existing checked word copies, ordinary call and outcome edges. Surface scalar programs continue to use their existing Core lowering. [Core word arguments](../../core/spec/SPEC.md#vc-007)

## 0.1-draft.62 - contract revision 61

A private Core provider can lend immutable bytes to a synchronous trusted C function. Each byte argument passes the original pointer and its length. Core checks the argument, keeps the view live on success and refusal, and requires the host to grant the declaring module. The provider must stay within the borrowed range, preserve its bytes, return without unwinding, and keep the address within the call. Parallel workers cannot reach this kind of leaf. Surface providers can use the rule behind their existing word interface. [Core rule](../../core/spec/SPEC.md#foreign-byte-inputs) · [Native receiver](../../core/bench/foreign/readonly-view/README.md)

## 0.1-draft.61 - contract revision 60

Core `bytefields` declarations name the extent and unsigned fields of an explicit binary encoding. Each field read or write uses the existing checked operation at its declared offset and byte order. A short view can still supply an early field, and a later refusal preserves earlier writes. The declaration query exposes layout facts to frontend tools. Surface continues to use its existing provider and nominal-domain rules. [Example](../../core/spec/examples/named-byte-fields.vive)

The Core declaration command distinguishes rejected source (65), file or import I/O failure (1), and invalid usage (2). Successful queries still return JSON and exit 0. [Core diagnostics](../../core/spec/SPEC.md#vc-018)

## Core sparse storage

Core VC-007 admits a checked move of occupied cells within one sparse backing. Wrapped deques use it after exact reservation to relocate their shorter run while retaining every resident. The operation accepts overlap, refuses a hole in its source or a new occupied destination, and preserves storage on refusal. Its exclusive input follows the existing resident-loan rule. [Core storage](../../core/spec/SPEC.md#vc-007)

## Reserved scalar buffer append

Core providers can append an original half-open scalar range into the reserved tail of the same buffer with `buffer.extend_within`. A checked refusal preserves the original buffer. Bounds count elements, including for floating-point values whose NaN payloads must survive the copy. The checker excludes aggregates, owners and a buffer with outstanding resident loans. The Surface provider interface can call this Core operation through its existing checked procedure boundary. [Core VC-007](../../core/spec/SPEC.md#scalar-buffer-extend) · [Surface VC-007](../../surface/spec/SPEC.md#vc-007) · [Positive example](../../core/spec/examples/storage-scalar-extend.vive) · [Owner rejection](../../core/spec/examples/storage-extend-owner.vive)

## Paired immutable slice positions

Core VC-005 admits a private cursor with two immutable typed slice roots. Each root retains its ordered descriptor identity on both exits. The slice join provider uses the pair to expose one clone source at a time, with custody of the partially constructed vector. [Reference and native cases](../../core/bench/slice-join/README.md)

## 0.1-draft.60 - contract revision 59

Surface S-OWNER-011 admits explicit checked incoming roles and terminal handler
forwarding in one private standalone unit. Header selectors require existing
caller-held values tied to the same exact root; they mint no authority. Static
handlers keep heterogeneous live frames separate until their duties agree.
Explicit outer returns and terminal handler forwarding preserve both ordinary
outcomes. Existing S-OWNER-009/010 returns retain their meaning; valid existing
source requires no migration. [Surface rule](../../surface/spec/SPEC.md#s-owner-011)

VC-004/005/011/012/013 gain this bounded Surface adapter. Core instructions,
ownership, descriptor identity, private visibility and host transport are
unchanged. No stored product, runtime closure, implicit cleanup or physical I/O
adapter is added. Public-tool and native qualification are recorded separately
from earlier gated module receipts. [Qualification guide](../../surface/tests/operations/whole_read/lexical/ADMISSION.md)

Matching source/tools `bb7619c0` pass 54 public-tool/Core receipts, two independent
320 Reference/960 native receiver matrices, and 280/840 actual provider-edit
observations plus two refusals. The `462e9907` reconciliation after Core's
word-demand/bounds release preserves all eight replay reports and 23 C files.
Existing nested/flat admission, native behavior and original whole-client
refusals remain unchanged. These checks do not establish physical I/O parity or
a whole-agent token-efficiency result.

## 0.1-draft.59 - contract revision 58

Typed Core calls can pass quoted UTF-8 text or escaped bytes directly to an immutable byte parameter. A provider can keep a fixed pattern in its implementation and expose only the data and results its caller supplies. Mutable parameters and positions tied to a different byte descriptor keep their existing restrictions. Existing source needs no migration. Surface scalar-0 keeps its existing syntax and admission rules. [Core byte arguments](../../core/spec/SPEC.md#quoted-byte-arguments) · [Surface provider rule](../../surface/spec/SPEC.md#vc-005)

## 0.1-draft.58 - contract revision 57

Surface admits bounded nested operation continuations in one standalone private unit. Calls resolve within the initial checked provider; exact anchors and all success/refusal duties remain explicit. Named word-result fields use canonical ASCII order, while bare return lists retain membership semantics. Existing flat contracts and diagnostics remain unchanged; no migration is needed. [Surface rule](../../surface/spec/SPEC.md#s-owner-010)

Core semantics, instruction set, host admission and D57 exact-descriptor rules are unchanged. The connector emits ordinary checked calls, with no stored product or runtime allocation added by this source form. Public API selection, imported private units and owning host routes remain closed. Matching source/tools `345647e9` pass seven public-tool cases, all legacy boundaries, 79 Reference/483 native observations and 124/128 policy controls. Same-path provider edits and repairs use actual CLI receipts. These finite results remain separate from older internal evidence and any general native-refinement proof. [Admission gates](../../surface/tests/operations/settlement/nested/source/integration/ADMISSION.md)

## 0.1-draft.57 - contract revision 56

A private Core record can depend on an incoming immutable byte descriptor. A checked library can validate that view and return metadata on either ordinary exit. When a position crosses a call, its byte root must be a bare argument. This protects both roots of a pair and distinguishes validating a parent from validating one of its windows. Helpers can work on a projected window locally and return words. [Core rule](../../core/spec/SPEC.md#positions-in-immutable-bytes) · [Native and interpreter results](../../core/bench/utf8/positions.md)

A provider can use the rule today in ordinary Core. Surface S0 retains its existing source profile. Its frontend reference identifies how to preserve a validated descriptor across a call. Previously admitted source needs no migration. [Surface provider rule](../../surface/spec/SPEC.md#vc-005)

## 0.1-draft.56 - contract revision 55

A Core call can pass a literal zero-count byte window beside its whole mutable parent in either argument order. The window can start at the end of the parent. An out-of-bounds offset refuses before entering the callee. A dynamic count does not establish this form of disjointness. [Core loan rule](../../core/spec/SPEC.md#vc-005) · [Both argument orders](../../core/bench/byte-windows/native.vive)

Core also adds `buffer.copy_within buf first stop dest` for `word`, `f32` and `f64` elements. Overlap copies from the original range, including floating-point payload bits. Invalid ranges retain all elements even for an empty or same-position request. Owned elements and live resident loans cannot be copied by this operation. [Core buffer rule](../../core/spec/SPEC.md#scalar-buffer-copy) · [Runnable word example](../../core/spec/examples/storage-scalar-copy.vive) · [Checked outcomes](results/core-checked-ranges.json)

Both additions use existing success and refusal continuations. Existing programs require no migration. The Surface reference describes the Core target for provider authors while the current Surface grammar and connector keep their existing scope. [Surface loan rule](../../surface/spec/SPEC.md#vc-005) · [Surface provider rule](../../surface/spec/SPEC.md#vc-007)

## 0.1-draft.55 - contract revision 54

An ordinary typed storage procedure can dispatch two named workers with disjoint whole-slot captures and receive both exit states. Four continuations cover the workers’ ordinary success and refusal combinations. A fifth retains the original inputs if dispatch cannot start. The checker follows nested calls, rejects nonmobile captures and requires concurrent providers to declare their contract. Native dispatch protects each worker through join and custody restoration. [Core worker rule](../../core/spec/SPEC.md#vc-008) · [Runnable example](../../core/spec/examples/storage-parallel.vive)

The source libraries define a capacity-one channel and phase-indexed sessions. `SessionNext<Tag,Element,Tail>` can select a different element layout at each phase. Successful transfer moves the whole buffer once. A refused send returns the original phase and payload. The mixed-layout client sends a word header followed by a record owning a Rust cursor, handles a full queue and closes live resources on peer closure. The underlying queue provider has an explicit serialization and descriptor-transfer contract. [Session rule](../../core/spec/SPEC.md#vc-011) · [Core observations](results/core-joined-workers.json)

Shahzad’s frontend can target these Core forms. The Surface reference preserves its existing private-operation and synchronous resource rules. The joined-worker notation and both source libraries are additions in this edition. [Surface boundary](../../surface/spec/SPEC.md#vc-008)

## 0.1-draft.54 - contract revision 53

Surface [S-OWNER-009](../../surface/spec/SPEC.md#s-owner-009) adds one private
operation declaration with direct success/refusal continuations. It derives the
complete private contract from fresh checked Core metadata, retains the exact
view and all duties, and forwards unwritten exits by identity. Explicit bodies
initialize raw words, exchange/release backing and return complete live roles.
Written empty bodies reject. All context formats preserve the declaration and
both exit contracts; source maps retain action locations.

Both references review VC-004/005/011/012/013. Core semantics and host admission
are unchanged, including D53 buffer contraction. The reviewed D53 source inventory
remains at `9d34bbe4`; this Surface adapter is not a new Core interface review.
The explicit `ok`/`err` syntax remains a historical experimental control. Existing
valid source needs no migration; private owning export, stored products, raw-word
arithmetic, imported body units and general async adapters remain unsupported.

The [frozen public-loader controls](../../surface/tests/operations/composition/public-source.json)
extend the original five positive and 26 refusal cases. Actual public-tool and
independent behavior receipts are recorded separately from the older probe runs:
source/tools `54450d13` pass [85 public-tool receipts](results/surface-operation-body-source.json)
and [six Reference/48 native observations](results/surface-operation-body-runtime.json),
including allocation refusal and three detected policy controls (18/18).
The [context-cost study](../../surface/authoring/operations/CONTEXT.md) retains the
small whole-context saving and custody-equal behavior mutations; no whole-agent
token gate or native-refinement proof follows from this admission.

## 0.1-draft.53 - contract revision 52

Core typed storage adds `buffer.shrink_to buf floor`. It can release unused capacity while preserving the initialized prefix and all nested element owners. A positive contraction can refuse. On that exit the caller keeps the original backing, capacity and elements. Admission excludes an outstanding resident loan because a successful allocator may move the backing. The ordinary `vector_shrink_to` library operation uses the same checked instruction. [Core rule and host boundary](../../core/spec/SPEC.md#buffer-contraction)

VC-004, VC-005 and VC-007 describe custody, loan exclusion and nested element ownership. Existing sources need no migration. The Surface forwarding profile retains its D52 admission and exposes the declared provider exits. [Surface loan rule](../../surface/spec/SPEC.md#vc-005)

## 0.1-draft.52 - contract revision 51

Surface [S-OWNER-008](../../surface/spec/SPEC.md#s-owner-008) admits private
whole-operation forwarding from an explicitly checked Core provider. The source
binds every retained word to a local literal; the derived private signature keeps
all remaining roles, exact view dependencies and both ordinary exit sets.
Success may return backing and a separate late duty while refusal returns the
original pending operation. Neither branch silently disposes of a duty.

Both references review VC-004/005/011/012/013. The existing Core checker still
admits each generated private procedure; its ownership, nominal identity,
visibility and host restrictions are unchanged. D51's mutable-split and inferred
generic-call rules are preserved without extending Surface admission to them.
The new `mutslice` query form remains outside the bounded operation projector.
The separately reviewed Core inventory is preserved; this edition adds no Core
instruction, new stored product or owning host ABI.

Existing valid sources need no migration. Ordinary imports named `core` retain
their imported value meaning. The canonical forwarding grammar is unchanged;
the new standalone provider profile has separate static admission rules.
Full-source private context includes the contracts of every displayed alias.
The [frozen source and behavior gates](../../surface/tests/operations/split/README.md#private-source-forwarding)
cover actual Surface translation and distinguish the older internal-plan runs.
The [source diagnostic](../../surface/authoring/operations/README.md) charges the
provider separately and does not satisfy the whole-agent or held-out token gate.

## 0.1-draft.51 - contract revision 50

Core storage adds a synchronous `split.call` over the initialized elements of one owned buffer. Two distinct `mutslice<T>` children can be forwarded to checked procedures. Either exit restores the caller's owner and ordinary operand dispositions. Previously committed exchanges survive a later refusal. The copied-word rule also applies through these calls. The paired Surface reference records the Core target and its current authoring boundary. [VC-005](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Executable partial refusal](../../core/spec/examples/storage-lexical-split.vive)

Core also accepts an omitted type list on an ordinary generic call when all parameters can be determined from the declared actual slots. The checked forwarded split example admits both spellings. Phantom parameters still need explicit arguments. Surface records the target spelling under [VC-007](../../surface/spec/SPEC.md#vc-007).

## 0.1-draft.50 - contract revision 49

Surface S-OWNER-007 admits one private incoming view and its dependent take duty,
with a checked public terminal that consumes the duty on both ordinary exits.
The source needs no fabricated finalizer. Paths that can trap or return before
consumption reject; already checked closed locals do not introduce a failing
guard. After consumption, normal range guards remain. `emit-core-unit` emits a
private typed procedure, distinct from the unchanged host export route.

Both references review VC-004/005/011/013. Core's existing anchor, visibility,
occupancy and host-admission rules remain unchanged; neither its instructions
nor its reviewed source inventory need a new contract. D49 word products and
D48 finite float families are preserved without a new Surface dependency.
Existing source needs no migration. Public/imported pending resources, split
owning returns, general pending cleanup and async adapters remain unsupported.
The [independent receivers](../../surface/tests/operations/retire/README.md)
retain preimplementation controls and generated qualification separately.

## 0.1-draft.49 - contract revision 48

Typed storage can read the upper word of an unsigned 64-bit multiplication with `mulhi`. An ordinary Vive library combines it with the existing low-word multiply. Surface multiplication retains its declared-domain checks. [Core rule](../../core/spec/SPEC.md#vc-001) · [Executable square of the largest word](../../core/spec/examples/storage-word-product.vive) · [Compiler and library qualification](results/core-word-product.json)

## 0.1-draft.48 - contract revision 47

A private Core procedure can declare one parameter `T:float`. Core checks its body at both `f32` and `f64`, including each ordinary exit and the handling of live resources on fault. A concrete call reaches the body for its own precision. The defining module's declaration query reports the authored family once, with its finite domain. Public queries omit that family. [Core rules](../../core/spec/SPEC.md#vc-001) · [Defining-module example](../../core/bench/declarations/finite-float.vive)

Surface's scalar selector accepts its existing word instances and rejects unsupported finite-family metadata. A private Core declaration grants no caller new access. The [execution and proof record](results/core-float-families.json) names the source reviewed for this lexical extension. The shared source inventory retains its separately reviewed revision.

## 0.1-draft.47 - contract revision 46

Surface's explicit word-instance selector additionally rejects nonempty or
malformed experimental `finiteDomains` metadata. Review of S-MODULE-005 and
VC-012/013 in both references confirms no admitted interface change: finite
float families, lexical private-family grants and float Surface transport remain
outside this profile. The Core companion and shared manifest need no semantic
change. Constraint-rejection tests do not qualify the unpublished Core prototype.

Core serial byte maps accept `with bytes` for forward, reverse and in-place mapping. A mapper borrows the same read-only context on every call and can pass a checked subwindow to a helper. Disjoint writable and captured ranges may belong to one allocation. A refused mapper preserves the completed output prefix. Both older map forms keep their Reference instruction sequences. VC-014 and VC-016 describe the Core addition and its Surface boundary.

The compiler source for this feature is `05b4243206f3f22a27ae9633a880277b0fd97342`. The first receiver ran the same tree at `8b50afd7`. The release record covers aliasing, partial writes, faults, retained step budgets and the comparison of the original executables with a clean rebuild. [Source and execution record](results/core-borrowed-map.json). The existing Surface source and host interfaces use the same rules as D46. See the [lookup example](../../core/spec/examples/storage-byte-map-context.vive) and [Core VC-016](../../core/spec/SPEC.md#vc-016) for the provider obligations.

## 0.1-draft.46 - contract revision 45

Surface S-MODULE-005 admits reusable opaque resource interfaces with explicit
checked finalizers. Only the defining module can bind Core operations against
its resource; the original private prototype allowed a repeated binding to
bypass private construction/termination. Public retained-owner helpers preserve
explicit edit custody, and resource-bearing source APIs remain unavailable as
host entries. Existing closed APIs and generated word transport are unchanged.
Existing private resource callers need no migration. Previously accepted
inferred owner parameters require an explicit `edit name:Resource` signature;
the one-owner helper limit still applies.

VC-004, VC-012 and VC-013 review both layers. Core's companion records existing
custody, module lookup, provider grants and host admission; no Core instruction,
ABI, runtime or source-review inventory changes. Preserve reviewed `38c543ed`
and all 311 paths. Original vector cases and the independent client remain
separate oracles. The [local full-flow record](../../surface/tests/collections/opaque/README.md)
now retains vector/helper qualification and the unchanged independent client at
`7d5a76c4`; a separate before/after opacity receiver runs at `2361978b`. The Core
boundary review covers the original `7d5` draft wording. Original source pins
and failed harness attempts stay visible. No timing, binary size, token gate or
native-proof claim is made.


## 0.1-draft.45 - contract revision 44

Surface S-EXPORT-001 adds opt-in named callable emission. `--export-name NAME`
chooses one public Core procedure; named shared helpers stay private and avoid
that name and public names from providers imported into the emitted unit. An
unused supplied provider still restricts the chosen public entry; it does not
reserve private helper names. Invalid names and provider collisions
leave caller output/map files untouched. Default generated bytes, source APIs,
result layouts and native refusal behavior are unchanged; existing callers need
no migration. Ordinary Core imports still reject duplicate public names.

VC-012 and VC-013 use Core's existing per-module privacy and host admission.
Core's companion records compatibility without changing its implementation,
foreign grants or D44 profiles. Preserve D44's reviewed `38c543ed` revision and
source inventory. Direct Surface floating, borrowed-view and provider-buffer
syntax remain pending; the independent S1 operation model is not a connector.

Freeze `02b0ca13` precedes implementation `8dc7a6b0`. The original and integrated
local execution cohorts retain their exact pins. Each compiler observes 976
Reference / 2,928 native cases, four admission refusals and four admitted
wrong-result controls, with nine empty sanitizer execution logs. A separate
executable comparison preserves eight default source/map pairs and four APIs.
Jeff's independent application replay on public `4cbe835b` remains separately
attributed. [Evidence and limits](../../surface/tests/named-exports/README.md)
No token-efficiency, native-proof or performance claim follows.

An admission repair enforces S-OWNER-001's existing explicit owner signature
rule after private type inference. Previously an unannotated helper parameter
could become an owner after the access and arity checks. Such source now rejects;
spell its retained input `edit name:Resource`. Two inferred owner parameters do
not bypass the one-owner helper limit. Scalar inference and declared-owner
lowering stay unchanged. Core's companion needs no semantic change: ordinary
Core admission, custody and host transport retain their existing contracts.


## 0.1-draft.44 - contract revision 43

Core adds three supported operations under VC-004, VC-007, VC-013 and VC-016.
A checked procedure can take the square root of a binary32 or binary64 value
at the same precision. A granted foreign leaf can accept or return a whole
word buffer on success. Refusal retains the prior owner, and the wrapper
publishes a buffer result only on success. The provider must release exclusive
access before returning the buffer. A Rust export can borrow word and byte
slices through a synchronous chain of checked calls. The callee can return
changed word arguments on either ordinary exit.

Surface keeps D43's private explicit word instances and callable ABI. The
three additions have Core fixtures. Direct Surface syntax for floating square
root, borrowed-view exports and provider-buffer transfer remains pending.

## 0.1-draft.43 - contract revision 42

Surface S-LIBRARY-002 admits private explicit `= target[word];` bindings from the
checked public Core query. A selected terminal operation determines each
resource's closed buffer or opaque ordinary representation; source and module
resource identities remain distinct. The new profile permits consumed scalar
snapshots while preserving old implicit owner and transition gates. Public
owners, borrowed/attached values, constraints and general generics remain out
of scope. Existing sources need no migration.

This extends Surface grammar/admission under VC-003, VC-004 and VC-012. Core's
companion records compatibility with existing generic substitution, custody,
privacy, fault and callable ABI rules. No Core implementation change or new
foreign grant is made. Preserve D42's reviewed `aa6021b9` source and inventory.

Implementation `922dd85b` follows frozen spelling and independent holdouts.
At `50d3a459` / tools `08ebe9d5`, each compiler passes 104 Reference / 312 native
observations, ten refusals, six admitted wrong-code controls and ten empty
sanitizer logs. Replay at `da457d38` repeats the observations with coherent tools.
[Exact evidence and limits](../../surface/tests/collections/direct/README.md#surface-qualification)
remain separate from source counting: 451 authored Surface tokens still exceed
the strongest Core control at 377/376. No minimum efficiency gate is claimed.

## 0.1-draft.42 - contract revision 41

A private Core position can borrow a particular shared slice slot. Even two empty slices of the same allocation have distinct slots. While the position is live, the program must retain its slot. A position can also own a file and return it on a declared refusal so the caller can retry. The shared windows library uses this rule to traverse both ends of a slice and return overlapping windows over the original storage. [Loans](../../core/spec/SPEC.md#vc-005) · [Resource responsibility](../../core/spec/SPEC.md#vc-007)

The declaration query reports the required type of the anchor slot. Current Surface call profiles cannot accept an attached position. The standalone C, safe Rust storage and owning-host targets also reject it. A local C package can select individual wrappers with repeated `--inline-root` options before the first source file, in either order with `--host-prototypes`. [Declarations](../../core/spec/SPEC.md#vc-012) · [Host exports](../../core/spec/SPEC.md#vc-013)

## 0.1-draft.41 - contract revision 40

Core can export a checked, read-only storage procedure directly to safe Rust on 64-bit targets. Live words and shared byte slices become Rust arguments. A successful call returns the declared word outputs in order. Ordinary refusal returns `None`. Checked packed reads cover both six-byte orders. A complete byte-equality loop can use slice equality when its bounds and exit conditions qualify. Partial spans follow the original checked control flow. [Rust admission](../../core/spec/SPEC.md#vc-013) · [Execution and proof](../../core/spec/SPEC.md#vc-016)

This extends the Core host profile under VC-007, VC-013 and VC-016. Existing RustHost schemas keep their calling convention. Surface’s consumed-word lowering from D40 keeps its own admission rules, and a Surface connector for borrowed byte views remains pending. Existing callers need no migration.

The ordinary shared-slice library also gains six catalogue entries under the existing key, order and loan rules. Prefix and suffix stripping return a remainder borrowed from the data slice. [Typed storage](../../core/spec/SPEC.md#vc-007)

## 0.1-draft.40 - contract revision 39

Surface S-LIBRARY-001 admits ordinary word-only callees that consume private
scalar argument copies on either ordinary exit. Each occurrence receives its
own value snapshot; caller values and domains survive. Output roles remain
initially vacant result slots or explicit singletons, and all payload guards
remain. Existing opaque-owner and transition bindings retain their narrower
both-exit scalar-retention requirement.

This extends Surface admission under VC-003 and VC-012 without changing grammar,
public ABI, Core occupancy or foreign authority. Existing sources need no
migration; newly admitted programs still require full Core checking. Preserve
D39/C38's reviewed Core revision `e077e698` and source inventory. No generic,
borrowed or direct collection connector is introduced.

Implementation `baadeeb7` follows frozen providers `a1f42e43`. At `ba67a0ba` /
Core tools `8b75c70c`, each compiler passes 192 Reference / 576 native observations,
separate explicit-val 4 / 12 controls, four admitted wrong-code detections and
two alias refusals. All 19 sanitizer logs per compiler are empty. A separate
worker-refactor reconciliation at `c6ddbb13` / tools `08a55ff9` repeats the matrix
and controls. [Evidence and failed-attempt dispositions](../../surface/tests/libraries/consumed-words/README.md)
No token, deployment-size or performance improvement is claimed by this change.

## 0.1-draft.39 - contract revision 38

Core `compact.len` reads the unread extent of an owned or shared compaction cursor. A caller can use that count to open a bounded view after consuming either end. The checked vector consuming iterator and drain use the same cursor operation. [Core operation and runnable example](../../core/spec/SPEC.md#vc-007)

## 0.1-draft.38 - contract revision 37

Core typed storage admits `u48le` and `u48be` for checked field reads, writes and maps. Each layout occupies exactly six bytes and carries its unsigned value in an existing word. A short view or an oversized write leaves the destination untouched. The standard `U48Order` family supplies both orders. The [example](../../core/spec/examples/storage-u48.vive) reads and writes a field and declares two maps that extract a pair of bytes.

This addition changes Core source admission under VC-007 and VC-016. Surface has no byte-map connector in this edition. Existing Surface and Core programs keep their current syntax and calling conventions.

## 0.1-draft.37 - contract revision 36

Core typed storage admits an owned or shared compaction cursor as the source of `slice.open`. The existing range and origin checks now cover the unread interval. The range is relative to the next item, including after either endpoint has moved. Even an empty result holds the loan until it is dropped. The Vec consuming iterator and bounded drain use this operation to lend their unread elements without transferring ownership. [Core rule](../../core/spec/SPEC.md#vc-005) · [Rust and native checks](../../core/bench/vector-cursor-slice/README.md)

Existing buffer and slice sources retain their behavior. Surface syntax, lowering and callable ABIs keep their D36 scope. Existing callers need no migration. Core callers using this new operand type must declare a checked range and end the loan before moving the cursor.

## 0.1-draft.36 - contract revision 35

S-OUTCOME-006 admits explicitly typed public copyable Result/named-sum inputs.
Existing syntax now composes these contracts across modules and through unbound
static-forwarding arguments. Complete and selected APIs include input-only sum
and payload definitions. Equal layouts/ranges remain nominally distinct.

Callable exports flatten parameters in declaration order, validating tags,
selected payload domains and zero inactive padding before the body, including
unused arguments. Invalid input traps without publishing output. Scalar-only
ABIs/APIs are unchanged; existing sources require no migration. New callers must
supply the full canonical outcome words. Standalone outcome-bearing entries,
public owners, nested values and Core-library outcome inputs remain unsupported.

Freeze `7ab539a4` precedes implementation `0ca7ab88`. At corrected source
`8e9c8718`, using coherent Core tools `06a1e940`, Clang/GCC each pass 182 Reference
and 546 native observations, eleven source refusals, three standalone refusals,
four historical promotions and six admitted mutations. The 79-case primary cohort
is unchanged. The first attempts correctly rejected code 3 under a historical
Code=0..1 contract; their incorrect promotion expectation was corrected and two
valid promotion holdouts added. Those failures remain distinct. All 56 sanitizer
execution batch logs are empty. [Evidence](results/surface-public-outcomes.json)

VC-003 and VC-012 use existing checked word calls and exports; Core instructions,
custody and foreign authority are unchanged. Preserve reviewed Core revision
`2e107e4b`, all 278 reviewed paths and 70 existing fixtures. Neither finite
integration nor editorial parity proves native correctness or token efficiency.

## 0.1-draft.35 - contract revision 34

S-MODULE-004 now forwards public value contracts across the private resource
modules admitted by S-MODULE-003. An explicit checked provider remains required.
Private prototypes/finalizers, public custody, borrowing and multiple providers
are not new forwarding targets. Alias calls preserve the existing transitive
acquisition restriction and ordinary owner/finalizer checks. Existing explicit
wrappers need no migration; the grammar and literal-only binding rules are unchanged.

The independently frozen contract is `96e6bbd1`. At `e7eda420`, using coherent
Core tools from `b424ee44`, Clang/GCC each pass 608 Reference and 1,824 native
observations, seven source refusals, absent-provider rejection, 40 grant refusals
and four admitted mutations. All 1,216 sanitizer execution logs are empty. Public
CLI APIs and ten alias/explicit Core/C pairs per compiler agree. Earlier build
failures remain failed attempts. [Evidence](results/surface-resource-forwarding.json)

VC-012's closed public value boundary composes with VC-004's existing private
custody rules. Core remains compatible through ordinary checked calls; there is
no new ABI, instruction, provider permission or proof claim. Preserve reviewed
Core revision `2e107e4b`, all 278 reviewed paths and all 70 existing fixtures.
This Surface connector was executed; unrelated Core suites are not relabeled as
fresh runs. Complete source counts and the whole-agent gate remain separate.

## 0.1-draft.34 - contract revision 33

Core storage procedures may declare `val name:word` to modify a private word
copy. A caller retains the original value on success and refusal, even when the
callee drops its copy. Unmarked arguments retain their existing write-back
rules. Repeated actuals and literals still require each applicable position
to admit them. Existing sources need no migration.

The [mixed-call fixture](../../core/bench/scalar-inputs/value-bindings.vive)
and [declaration check](../../core/bench/scalar-inputs/ValueBindings.lean)
cover both ordinary exits, a loop back edge and generic specialization.
VC-002, VC-007 and VC-012 describe the checked Core source at `2e107e4b`.
Surface argument intent, capture rules, library guards and the host ABI keep
their existing contracts.

## 0.1-draft.33 - contract revision 32

S-MODULE-004 adds bounded static forwarding from an imported public function.
Named scalar literals bind target formals; the unbound names/order and all nominal
contracts determine the exposed signature. Public body inference, captures and
runtime closures are not introduced. Private/missing targets, invalid literals,
resource/provider graphs and excessive elaboration reject. Context retains the
actual declaration; the body editor fails closed. Ordinary explicit functions
retain their contracts and require no migration.

The initial 33-case freeze precedes implementation. Eleven later peer holdouts
use asymmetric positional weights because a commutative sum could hide actual
argument swaps. Preserve both corpora and the original 192 policy cases. At
`0454add4`, Clang/GCC each pass 944 Reference and 2,832 native observations,
fourteen located refusals and six admitted literal/position mutations. All 176
sanitizer batch stderr logs are empty. Initial harness transport failures and an
interrupted integration attempt remain recorded separately; none is a pass.
See the [complete evidence](results/surface-static-forwarding.json).

The affected boundary is VC-012 public contract closure. Core's companion stays
compatible through ordinary calls, inlining and word exports. No instruction,
ABI, grant or theorem changes. Preserve reviewed Core revision `71482339`, its
266 paths, all 69 existing fixtures and every VC/SF/RP mapping, including SSH.
The affected connector is executed; unrelated Core fixtures are not rerun.
This additive syntax remains a development profile, with no whole-agent token
gate or production syntax freeze.

## 0.1-draft.32 - contract revision 31

S-MODULE-003 adds private resource and Core-provider bindings inside bounded
Surface modules. Public wrappers expose only scalar inputs and closed copyable
results. Defining-module finalizers, distinct Surface resource nominals and the
original checked provider identities survive linking and aliases. The existing
two directly acquired owners, one retained helper parameter and live-caller
acquisition restrictions remain separate limits. Public custody, imported owner
transitions, borrowing and multiple providers remain excluded.

At `8be685ad`, both compilers pass 336 Reference /1,008 native observations against
the unchanged 42-case owner oracle, plus ten located source refusals, a missing
provider, 16 grant refusals and an admitted wrong-owner mutation. All sanitizer
execution logs are empty. Six import-free emissions match `18994e03` byte for
byte; that comparison is not a new native run. The [complete evidence](results/surface-resource-modules.json)
retains the exact source, Core-tool pin and refusal transformations.

This is additive source admission with no import-free migration. Adding imports
still requires public value domains in exported contracts. Source-only edit
tokens do not bind providers; the editor without a provider argument fails
closed. Core's companion remains compatible: no new operations, ABI, foreign
grant or native theorem. Preserve the `71482339` reviewed source pin, all 266
source entries, 69 existing fixtures and VC/SF/RP mappings including SSH. The
affected Surface connector was executed; unrelated Core fixtures were not rerun.

## 0.1-draft.31 - contract revision 30

**Assignment-context follow-up.** A scalar literal leaves its inferred numeric
domain unresolved during outcome discovery. Assignment to that local must still
visit a known helper on the right-hand side. Sixty-five later cases isolate each
expression entry and cover assignment, branches, loops and typed parameters;
they cannot borrow inference facts from another public entry. At `63e68f70`,
Clang/GCC each pass 130 Reference /390 native observations, both strategies,
refusal and mutation controls. All 22 earlier inference emissions are unchanged.
This restores definite-expression discovery without inferring an input's entry
outcome contract from replacement. D31/C30 and Core contracts remain unchanged.

**Definite-context inference correction.** Later peer holdouts exposed valid
tag-named helpers rejected inside scalar expressions or when returning a
different named outcome. The repair distinguishes definite expressions from
still-unknown constructor arguments while preserving contextual constructor
priority. Fifty-five frozen cases at `feae7597` pass 110 Reference /330 native
observations per compiler, both strategies and Clang/GCC O0/O2/sanitizers, plus
an untyped-constructor refusal and an admitted wrong-value mutation. Forty-four
prior named-module Core emissions are byte-identical to retained `19810400`
artifacts; their earlier native records keep their original pins. This restores
the intended inference contract without changing grammar, Core instructions or
ABI. The companion remains compatible; D31/C30 and the Core review pin remain
unchanged. See the [separate inference evidence](results/surface-inference-contexts.json).

S-MODULE-002 admits reusable pure named-outcome contracts with closed public
scalar payloads. Declared module/type identity survives aliases and diamonds;
equal layouts do not erase nominal distinctions. Contextual tags preserve lexical
payload calls and qualified helper targets. Public API responses include root
exports and their closed outcome/domain contracts while excluding private or
unused imported types. Existing tag/payload word transport is unchanged.

The original eighty literal cases precede implementation. Eight later holdouts
repair inference for a definitively scalar helper initializing an unannotated
local; unknown constructor arguments remain conservative. The final cohort at
19810400 passes 352 Reference /1,056 native observations per compiler, both roots
and call strategies, Clang/GCC O0/O2/sanitizers, thirteen located refusals and an
admitted swapped-payload control. Initial a83ac44d observations retain their
separate source pin. This is finite evidence, not native refinement or a token win.

This adds accepted pure-module sources without changing existing scalar/Result
ABI or Core instructions. Public outcome inputs, nested/resource/generic imports
and Core-library composition remain excluded. No migration is required for the
prior pure profile; newly exported sums require public scalar payload contracts.
Preserve e7b4298e's scalar/B-tree companion text, the 71482339 reviewed Core pin,
all 266 source entries, 69 fixtures and VC/SF/RP mappings including SSH. This
edition neither refreshes that review nor reruns the unrelated Core fixtures.

## 0.1-draft.30 - contract revision 29

**Lexical-resolution correction.** The module resolver preserves the distinction
between a contextual constructor and its lexical payload calls, including nested
`Ok(Ok(n))`. An imported scalar `Ok`/`Err` previously could capture a same-named
entry helper; explicit qualified calls retain their named target. The independent
60-case regression runs with and without those entry helpers, both lowering
strategies and Clang/GCC O0/O2/sanitizers. Original module and four-arm reuse
controls also pass after the repair. Existing evidence keeps its original pins.
This restores the intended defining-module contract; D30/C29, the Core ABI and
the reviewed Core source pin remain unchanged.

Surface S-MODULE-001 admits bounded pure domain/scalar/Result module graphs.
Imports resolve below the entry directory, public members remain qualified,
nominal identity follows declared module paths, and private bodies are checked
without becoming public. Aliases and diamond imports preserve identity; equal
ranges do not erase it. Loading rejects cycles, path escapes and aggregate work
beyond its bounds. A later cached-leaf holdout exposed an import-order-dependent
depth check; complete graph depth is now checked before admission.

Import-free source keeps its previous behavior. Adding the first import selects
closed public domain signatures and module-qualified API domain IDs; expose
required domains with `pub` and update consumers of that metadata. Named-sum,
resource, Core-library and generic imports remain unsupported. Existing owner
semantics and the SSH example remain intact.

The independent 36-case corpus and eleven refusals precede implementation. Both
call strategies pass Core admission, Reference and native O0/O2/sanitizers under
Clang and GCC, with exact trap-output preservation and an admitted dependency
mutation. Source tools bind all dependency bodies separately from the API
fingerprint and reject stale root edits. Root replacement is atomic; it is not
a multi-file transaction or native-correctness proof.

Core's existing scalar/Result calls, guards and word exports are compatible;
no Core implementation, loader, foreign grant or public ABI is changed. The
companion and manifest record that boundary. Preserve the separately reviewed
71482339 / 266-source inventory and all 69 Core fixtures. This Surface edition
does not claim a newer source review, whole-agent saving or production freeze.

**Later Core scalar admission.** A literal or repeated actual can be checked through a supported primitive whose operands and destinations exclude the selected scalar. The checked call path must preserve that slot on both ordinary outcomes. A capacity operation that writes into it remains ineligible. This change shipped after the separately reviewed 71482339 source inventory. [Core scalar admission](https://github.com/vive-code-lang/vive/commit/b737e2251c2eb592ee456e4ee087a8a959cc37a0)

**Borrowed B-tree cursor copies.** A map reader and a set-algebra cursor can each be copied on their original views. The positions then advance independently. Allocation refusal preserves the original and returns no copy. This ordinary library change also shipped after the 71482339 review. [Core cursor copies](https://github.com/vive-code-lang/vive/commit/e3d87918f1836feac9c0ebe886cdf89fcd0adefb)

## 0.1-draft.29 - contract revision 28

Surface S-OWNER-006 admits two live opaque synchronous owners with strict LIFO
consumption. Existing single-owner sources retain their ordinary outcomes and
trap contract. Continuing paths track ordered bindings, and the emitter preserves
their actual cleanup continuation after acquisition/transition joins. A later
six-case holdout exposed a stale outer cleanup path; final Core admission caught
it before publication. Ordinary cleanup and complete error composition remain
explicit. No new syntax, runtime owner registry, Core operation or public ABI is
introduced. The existing per-owner, private-helper and foreign-grant rules remain.

The new 42-case two-file oracle and six later join holdouts check values, identity,
ordered events, finalization counts and unpublished trap outputs. The admitted
wrong-handle mutation demonstrates why nominal admission/counts alone are not
enough. Original failed harness attempts remain failed; complete runs use the
rebuilt Core source identified in the separate evidence. This is finite evidence,
not general provider-fault safety or a token/performance result.

Surface binding explicitly rejects paired/alternative-origin dependency facts;
query inspection continues preserving them. The companion documents compatibility
with existing Core slots/calls/joins and retains D28's source pin, all 261 inventory
rows and 69 fixtures. No newly reviewed Core implementation is claimed by this
Surface-only contract update. Borrowed connectors and broader resources remain
open; the SSH example and all VC/SF/RP mappings are preserved.

## 0.1-draft.28 - contract revision 27

Core private paired positions retain two ordered exact views through packing,
unpacking, movement, calls and returns. Named role fields determine the roots
independently of physical field order. Returned references with alternative
origins remain distinct and may outlive the position while their roots stay
live. Lazy ordered-set algebra uses these ordinary library contracts. The
checked query reports `pairedFrom`, `pairedRoots` and lexically visible
`pairedFields`; a null `anchor` alone does not mean an unscoped nominal.

Ordinary scalar forwarding may terminate at retained by-value word inputs of a
trusted foreign leaf without gaining a new lexical grant. The ordinary
`i64_to_f64` helper rounds full signed words to binary64 nearest-even; the
unsigned instruction and Surface numeric defaults remain unchanged. Paired
positions retain the freestanding owning-host export refusal. Existing source
remains admitted; the new pair annotation cannot replace an origin union.

This companion preserves the complete incoming Surface D27/C26 three-cause
outcome and declaration-query refresh release, including its separately based
execution evidence. Broader Surface borrowed-position lowering remains
pending. The closed-jobs and FIFO studies retain their finite model and
execution scope; they do not establish a general scheduler or native proof.
The inventory retains 247 prior rows and adds 14 source paths. All 65 prior
fixture records remain in order; four admission fixtures are appended. The
retained foreign-word fixture intentionally advances with its reviewed source.


## 0.1-draft.27 - contract revision 26

Surface S-OUTCOME-001 now admits up to three scalar fields in a copyable named
alternative. This preserves an operation failure and two ordinary finalization
causes as independent nominal values, including zero. Existing tags, inactive-word
zeroing, local/parameter value copies, inference and trap behavior are unchanged.
Previously admitted programs keep their transport and require no migration.

The third field is an additive bounded Surface profile change; the existing Core
multiword export/call boundary supplies the resolved shape without a new operation
or ABI rule. Owned alternatives still allow only one owner and one scalar; wider
owner payloads reject. The one-owner limit, ordinary cleanup policy and distinct
Core/native Fault boundary are unchanged. General records/arity remain open.

The 32-case corpus and source were frozen at `1cb2deb`, implementation at `8e15f99`,
and replay at `28b812a`. Each Clang/GCC run passes 68 reference /204 native
observations, ten refusals, two admitted mutation controls and two standalone
System cases. Actual tools were built at `1cb2deb`; D26's source integration is
not relabeled as their execution base. A separate rebuilt-tool cohort at
`3e20636` passes the same complete matrix after D26 integration. Earlier two-field sources and observations
remain intact, with the exact old three-field declaration refusal explicitly
promoted. 94 previous emissions/maps are unchanged. The shared review retains
D26's 247 source rows and all 65 fixtures without refreshing the Core source pin.

## 0.1-draft.26 - contract revision 25

Core shared-reference and typed-slice results can declare several possible
incoming origins with `@left|right`. Every origin stays live on both ordinary
exits and remains protected while the result is live. Local read-loan joins
retain every possible parent; forwarding must cover them all. Separate outputs
on distinct exits can express a dependency on only the selected input.

The checked declaration query reports multiple origins in `loanFromAny` and
retains `loanFrom` for a single origin. Scoped records still require one exact
shared view, and an owning-host returned loan still requires its single shared
receiver. Existing single-origin programs need no migration. The runtime keeps
one reference or slice; no origin tag, host ABI or Surface connector is added.

VC-005/012/016 record the additive admission and its proof boundary. The local
retention/coverage lemmas do not prove complete checker or native refinement.
The committed ordered-client native check observes status and value; the
owner's separate pointer-origin corpus retains its own qualification scope.

The reviewed source is the exact D25 plus returned-origin composition. All 240
prior inventory row objects remain in order, with seven borrow-origins paths
appended for 247. All 65 fixture records and their 64 distinct source bodies
remain unchanged. S-INFER-002 and all incoming Surface state are preserved;
the separate cursor algebra and model follow-up are excluded.

## 0.1-draft.25 - contract revision 24

Core's scalar-input certificate now admits unchanged inputs across disjoint
record packing/unpacking. The B-tree libraries also admit projected ordered keys
under `K:ord`, preserving payload duties. Duplicate `try_insert` returns the
incoming key; occupied `btree_entry` still requires a disposer. These are additive
Core admission changes under VC-007/012, so the paired edition and shared
contract advance. Existing programs need no migration. Surface snapshots,
parameter modes, syntax, lowering and host ABI remain unchanged.

The guarded directional byte-scan lowering preserves the final loaded byte and
cursor/count results, with scalar propagation and partial-refusal fallback when
guards fail. Its local memory proofs remain separate from native/toolchain
correctness. The internal Reference/Operations split reduces Lean dependencies
without changing the existing machine transition body. Build measurements and
program runtime measurements remain separately attributed.

The source review retains Shahzad's S-INFER-002 checkpoint and all prior 228
source-row objects, then adds 12 selected paths for 240. All 65 fixture records
and 64 fixture source paths remain unchanged. The returned-loan multiple-origin
extension and separate model follow-up are outside this edition.

## 0.1-draft.24 - contract revision 23

Surface's bounded implementation now resolves exact private copyable-outcome input
contracts under S-INFER-002. Calls, typed bindings and explicit returns can remove
repeated annotations; public/Core/owner boundaries stay explicit. Historical
refusals remain recorded, with the now-resolvable source separately promoted.
Both references review this extension. D24/C23 is retained: the candidate grammar
already permits omitted private contracts, and resolved Core admission, ABI,
custody and shared VC contracts do not change. The Core source-review inventory
and separately qualified OR/byte-library evidence remain attributed to their
existing revisions. No Core/native proof follows from inference.


Core System and typed storage now admit `or dst a b`, the bitwise OR of two
unsigned 64-bit words. This adds a public Core operation under VC-001, so the
paired edition and shared contract advance to D24/C23 under the maintenance
policy for observable source admission. Existing valid Core programs retain
their semantics and need no source migration. Surface syntax, checked arithmetic,
lowering support and host ABI contracts are unchanged.

A result-width bound for OR requires both operands to fit that width. The
separate private low-word recurrence selection relies on unobserved upper bits,
not a bound on the logical word. Formal parameters remain full width, and
reference analysis does not establish general renderer/toolchain correctness.

The source composition preserves incoming Surface context/editing work. All 215
prior source-row objects and 65 fixture records remain in order; `Constants.lean`,
the value-syntax README and `word_or.py` join the reviewed inventory for 218 sources. Existing proof, native and corpus evidence retains its recorded
source scope.

## 0.1-draft.23 - contract revision 22

Core adds opaque consuming B-tree map/set iterators through existing library
resource rules. Front/back transfer, exact remaining length, named ordinary
disposal and empty-only release stay distinct. Settlement duties move with
transferred values and do not delay release of an empty iterator.
Surface collection lowering remains pending. Preserve D23/C22, all 200 prior
source-row objects and 65 fixture records; append only the 15 reviewed iterator
source/doc paths for 215 sources. Original native/timing qualification remains
separate from this source composition.

Core separates typed-storage declaration and instruction resolution into
`Vive.Values.Check.Resolve`, exposing Lean helpers while retaining full custody
and admission checks in `withChecked`. Surface contracts, lowering obligations
and the host ABI are unchanged. The reviewed inventory appends only this module
to the existing 199 rows; all 65 fixture records and D23/C22 are preserved.

Surface implementation-status follow-up: S-OWNER-005 admits existing `while`,
`break` and `continue` forms when every continuing edge preserves entry custody.
Private `edit` helpers retain their owner on return; an owning caller may consume
and return, without disabling the zero-iteration path's later trap cleanup.
Twenty frozen real-file cases and six source refusals pass both emitters and C
compilers. The old unchanged `while false {}` refusal is explicitly promoted to
admission; other owner refusals remain. No grammar or Core instruction changes,
so D23/C22 and the reviewed 190-source/65-fixture inventory remain unchanged.
Custody checks do not establish termination, cancellation or native refinement.

Core now admits an unrelated literal or repeated read-only scalar across shared
field/word reads and borrowed equality/comparison when the complete checked
forwarding closure preserves its value and occupancy on both ordinary exits.
Shared reads write their destination; comparisons conservatively include both
operands and the result. A selected scalar write on either exit still rejects,
even when it restores a known value. Existing valid programs need no migration;
some previously refused calls now qualify under this body-dependent rule.

VC-007, VC-012 and VC-016 distinguish source admission, reference-slot preservation
and the local comparison initialization/restoration lemma. The latter preserves
outside caller slots but does not prove the complete key-lowering pass, native
emission or provider behavior. Native scalar selection, the host ABI, byte-window
exclusions and direct trusted foreign-leaf requirements remain unchanged.
Surface gains no syntax, connector or host grant; S-OWNER-004 remains intact.

The source composition preserves public `3865a52f` and the six accepted `7add70ce`
postimages. A maintained refusal-edge write fixture accompanies the existing
borrowed-read positive. The 186 existing source rows and 63 fixture objects stay
in order; four inspected paths and two admission rows bring the totals to 190
and 65. The original joined `0fe285dc` qualification remains distinct from this
composition; its eleven ordered-library/docs/consumer paths are excluded.

The composed source builds `vive` and `nativeC` with pinned Lean 4.19.0. Both
added source-admission fixtures pass. The existing scalar-inputs replay passes
with GCC 13.3 at `-O2` under fail-stop ASan/UBSan. The replay records 15 reference
observations, 35 export requests including 16 expected refusals, and 141 native
assertion calls including five borrowed comparisons. This is finite functional
evidence, separate from the original qualification, general native refinement,
Surface execution, broad conformance and timing.

## 0.1-draft.22 - contract revision 21

Core's reviewed release adds private anchored field wrappers and exact direct
projection/joins, sparse occupancy masks, BTreeSet ranges and grouped iteration,
with separate signed-product reference/native boundaries. The existing detailed
review record below preserves original qualification sources and scope. Retain
reviewed `8c8a9d89`, all 185 reviewed sources and 63 Core fixture rows.

Surface implementation-status follow-up: S-OWNER-004 admits one explicit private
`edit` owner in a Surface body. Ordinary returns and private trap/error exits
retain custody; the owning caller performs cleanup. Ordinary Result propagation
can retain the helper input without abandoning the caller's responsibility.
Source checks forbid copying, consuming, replacing or acquiring another owner.
Public owner inputs, private take bodies, loans and cancellation remain excluded.
Existing candidate parameter spelling and Core typed calls cover this additive
subset, so D22/C21 remains unchanged. Original thirteen-case replays, later mixed
parameters/propagation and deliberate lost-owner/swallowed-trap controls retain
separate provenance. No token-efficiency or general native-proof claim is added.

## 0.1-draft.21 - contract revision 20

Surface implementation-status follow-up: S-OWNER-003 supports a retained input
on refusal while success produces a new owner. Both source edges end the old
binding; the selected arm binds exactly the owner live on that Core exit and
installs its terminal handler before scalar guards. Ordinary refusal policy is
explicit; no retry or scalar error is inferred. The twenty original observations
and four new cases, later guard holdouts and rebuilt-Core results retain separate
provenance. The existing candidate spelling and Core contracts are unchanged.
Preserve D21/C20, the StoredWord/ByteLayout review pin, all 167 reviewed sources
and 59 Core fixture rows. Complete-source accounting is slightly larger than the
preceding client, so no token-efficiency gain or acceptance gate is claimed.

Core optimization follow-up at `b899412ceeaf7010d9c3094db86c63e9364e9502`: a closed compared-word upper bound can discharge a packed store's value-width test. Address/extent checks remain independently justified; bypasses, changed words and passed call arguments retain the needed value check. The reachable-reference value/store results keep readable-operand premises, ordinary refusal and prior-write behavior. Source, admission and host ABI contracts are unchanged, so D21/C20 remains current and existing programs need no migration.

Six byte-layout/extent definitions also move verbatim from `ByteMap` to `ByteLayout`; parser, checker and the six consumer bodies retain their semantics. All 161 prior inventory objects and58 fixture objects remain in order. Five inspected StoredWord/history/harness/fixture paths and the layout leaf bring the inventory to167; one admission-only row brings fixtures to59. Separate exact `ae38400a` and `3af029ab` owner qualifications retain their recorded tools and profiles; the19-path composition and incoming31-path Surface correspondence are source checks, without a new whole-b899 runtime, Audit or timing claim. The S-OWNER-002 status, corpus, evidence, strengthened checks and unrelated progress fields remain intact. This companion adds generation checks and focused text/source-link rendering; earlier broad reader/native evidence keeps its original pin.

Surface implementation-status follow-up: S-OWNER-002 admits an immediately
matched private owning outcome with one consumed input and the same returned
owner slot on both ordinary exits. The returned binding and terminal handler
precede scalar guards; error zero retains its error arm. No owning outcome is a
copyable value or public ABI. The original twenty-case oracle, later arm/payload
layout checks and rebuilt-Core replays retain distinct provenance. Existing
candidate syntax already covers the spelling; D21/C20, the reviewed Core pin,
all 161 inventory paths and 58 Core fixture rows remain unchanged. The companion
records unchanged Core instruction, custody, foreign-grant and ABI rules.

Core typed C exports now admit zero result words. A status-only entry returns `bool`, uses `(void)` when it has no parameters, and retains ordinary refusal/fault and prior-byte-write behavior. The one-word CLI remains unchanged. Direct trusted C word leaves also admit literals and repeated live words when each selected input survives both ordinary exits. Vive forwarding still requires a checked-body certificate. These additive admissions preserve existing valid signatures and transport; providers retain their declaring-module, ABI, output-initialization and nounwind obligations.

The hidden owning entry can qualify only a classified mutable receiver control pointer. Whole-graph restrictions and disjoint complete inline storage, outputs and live backing remain required. The finite-trace access model assumes correct footprints and C pointer origins; its correspondence to generated C is source review. Raw entry validation, Rust validity and provider behavior remain separate. The reference-machine module extraction preserves its definitions and the public host driver; it adds no execution semantics.

This review uses composed `0d59509095580b7537b4aa3f92d2051fffbc61e7`: non-specification Core equals qualified `aac0e6f1`, Surface compiler equals published `9b32882`, and the twelve later `8e1189c` documentation/data/fixture postimages are preserved. All152 previous inventory objects and57 fixture objects remain in order. Nine inspected paths bring the inventory to161; one direct-foreign admission row brings it to58. The existing host-named-results row retains its dedicated execution scope. Shared composed-source scalar/status and receiver qualifications retain their recorded tools, compiler profiles and raw receipts; this companion runs focused admission/export and reader checks, without a new broad runtime, Audit or timing campaign.

Surface's private explicit copyable outcome parameters, S-OWNER-001, singleton payload reconstruction, evidence/profile keys and active transition work are preserved. The complete cold policy source result remains368 tokens versus329 for the direct source (11.9% more); no source-count acceptance gate is inferred. This Core update introduces no Surface Unit type, public result elision, general foreign connector or owning-host connector.

## 0.1-draft.20 - contract revision 19

Surface implementation-status follow-up: S-OUTCOME-005 admits explicitly typed
private copyable Result and named-outcome inputs. Calls snapshot complete values
left to right, preserve exact nominal contracts and isolate parameter assignment.
Public and Core-library inputs remain unchanged; resource payloads are excluded.
Both strategies reuse existing Core words/calls and retain the modeled-trap
finalizer when a helper traps while an owner is live. The candidate grammar
already admits these annotations, so this additive subset update retains
D20/C19 and the reviewed `1270a564`/152-path inventory and 57 Core fixture rows.
The companion Core text records the unchanged instruction/admission/ABI boundary.
The 176-case frozen oracle, later holdouts, six standalone clients and original
thirteen-case owner integration retain their own recorded revisions.


Core adds infallible `slots.find` with first-hit/original-limit semantics over owned or shared sparse storage. It reads both bounds before an aliased destination and moves no resident. Native emission reserves exactly `vv_slots_find`, while foreign and host destructor symbols share ASCII identifier/C11-keyword admission. Existing valid names and host transport remain unchanged. A keyword destructor must be renamed in both its grant and provider. The added source operation and explicit admission boundary advance the paired contract to19; no Surface collection or foreign connector is implied.

LinkedList gains anchored shared and ordinary consuming double-ended iterators with exact remaining length, original-arena recovery and empty-only release. Outstanding resource duties remain explicit. The map reader uses bounded occupancy search; the set retains its existing scan. `bits_count_ones` is an ordinary word library, and moving the linked standard model to `Vive.Std.Model` preserves its `Vive.Standard` namespace and existing service entry. Source-slice tokenization changes no lexical rule.

Closed fixed-byte certificates establish minimum live-view extents from measured lengths, copies and comparison edges. Joins and interference retain the checked fallback; value-width refusals and prior visible writes remain. Their reachable-reference results do not establish native pointer validity, C/Rust refinement or performance at this source pin.

The deliberate review targets `1270a56400ef3e03dba6d2a4e765830994253e7a`, including published Surface `38e24d1`. All139 previous inventory objects remain in order;13 reviewed model, certificate, library, guide and fixture paths bring the inventory to152. All54 previous fixture objects remain unchanged; occupied search, fixed byte fields and LinkedList iteration add three admission-only rows. S-OWNER-001, VC-004, singleton reconstruction and their original evidence/corpus/status metadata are preserved. Owner native, allocator, product-correspondence and timing results retain their exact original source and run scope. This companion adds focused admission/export and reader/generator checks, not a broad native campaign or Audit.

The final companion also preserves published Surface `03a453b`: unique owner nominal/mode permits a different Surface owner parameter name while scalar names, evaluation order and physical Core formal order remain exact. Its direct-owner corpus/evidence and bounded stdout/stderr query diagnostic fix retain their original source provenance. These Surface changes leave the reviewed Core source pin at `1270a564`.

## 0.1-draft.19 - contract revision 18


Surface implementation-status follow-up: S-OWNER-001 adds the experimental
`resource H using finish;` binding clause, direct acquisition matching and
private edit/take prototypes. Ordinary finalization remains explicit; generated
cleanup covers modeled Surface traps only. The clause is additive to candidate
S0 and reuses the existing reserved word. Existing admitted programs and Core
contracts/ABI are unchanged, so this bounded status update retains draft19,
contract18 and the reviewed `0f3a1722`/139-path inventory and 54 Core fixture rows.
VC-004 now records only the single-owner synchronous connector. A follow-up
selects its unique owner formal by exact nominal/mode while preserving scalar
names and argument order; no forwarding adapter or new syntax is required. Anchored values
and broader resource/loan/concurrency profiles remain pending. The independent
thirteen-case oracle, later holdouts and replay source bases remain distinct.


Core adds private `anchored Root` records whose direct argument/local slots name one exact live shared view. Construction, movement, calls and both ordinary exits preserve that association; equal root types do not permit substituting another view. Nested storage, generic erasure and freestanding owning-host export remain refused, including a disposable word-only position. VC-005/007/012/013 in both references record the source rules, nullable nominal `anchor`, scoped-formal `loanFrom` and the host boundary. The anchor occupies no runtime field. Existing unanchored programs and host ABIs remain valid; query consumers must preserve the new dependency facts. No source migration or automatic Surface collection/resource/cleanup connector is introduced.

Ordinary libraries supply borrowed vector/deque/hash iterators, B-tree bounds, double-ended ranges and directional readers, and packed-byte writing. Their resident loans, endpoint behavior, acquired scratch and refusal effects remain explicit. Valid balanced-tree and lawful stable-order premises do not establish corrupt-tree diagnosis or repair. The bounds/range models are distinct from source/native refinement, and empty readers may retain scratch until dropped. Surface retains its pending collection/traversal connectors. D18 scalar-forwarding commitments, current word-library snapshots and both-exit domain guards are preserved.

The interface review targets exact `0f3a1722a27fe80e9c5897ac20e5e9ea4289b377`, composing the60-path anchored-reader donor with the current scalar/lookup and remaining-bounds integration. All129 prior inventory objects remain in order; ScopedRecords, three collection source files, two interface guides and four model/reference files bring the inventory to139. All52 earlier fixture objects remain unchanged; anchored-source admission and owning-export refusal add two focused rows. Remaining-byte certificates also carry measured upper bounds through copies/comparison edges and run in owning workers, without changing source outcomes, store-width checks or checked fallback. Owner qualifications retain their exact source/product and GCC/Clang scope; this companion supplies no new broad native campaign, Audit, timing result or general C/Rust refinement claim.

The combined companion also preserves published `e4d7180f` and Shahzad's `e8a06d87` Surface follow-up: omitted library outputs require explicit singleton domains, present words remain guarded, and the singleton evidence/corpus keys and separate opaque-owner fixtures remain intact. These Surface results retain their own source provenance; the Core interface pin stays at `0f3a1722`. The fixtures do not implement generated resource cleanup.

## 0.1-draft.18 - contract revision 17

Core admits word literals and repeated live scalar actuals through checked Vive helpers, including mutually recursive helpers, when the complete reached formal set preserves exact value and occupancy on both ordinary exits. Every receiver must be a live scalar in a checked body and remain outside byte-window descriptor positions. Writes, moves, drops and foreign receivers still reject. Byte memory may change through other admitted operations. The reference-history preservation theorem does not establish recursion termination, a caller continuation after fault or general native refinement.

This is an additive change to observable Core source admission, so the shared contract advances to 17 and the paired reference to draft18. Existing valid calls remain valid; no migration is required. VC-012 explains why declaration types/exit masks alone do not certify forwarding, and VC-013 preserves the current C ABI, host value profiles, alias rules and foreign-module grants. Surface syntax/lowering and the published experimental word-library bridge remain unchanged, including its snapshots, both-exit payload guards and explicit dependency/authority limits. The earlier implementation-status updates retain their own actual replay provenance.

The reviewed source is `2b0de086525f0bc47712ed31982eecf8e249d5ee`, composing public `dc277de0` with standalone donor `46f1346d`. The nine donor postimages and the complete current Surface bridge/checkpoint are preserved. All 125 prior source paths remain in order; `Optimize/Compaction/Close.lean`, `Optimize/Compaction/Vacancy.lean`, `ResultRanges.lean` and `ScalarForwarding.lean` bring the inventory to 129. The original compaction proof paths, `WordInputs`, `RemainingBounds` and `RemainingPlan` remain. All 52 registered fixture objects are retained. Owner source/proof and focused native controls retain their original exact-source scope; this companion adds no broad runtime, Audit or timing campaign. Pending general bounds, anchored-query and Standard model donors remain outside this pin.

## 0.1-draft.17 - contract revision 16

S-LIBRARY-001 additionally reconstructs an omitted payload only when its explicit Surface domain has one value. Present words remain guarded; error zero retains its tag. This adds no grammar, primitive Unit, Core output or public ABI change. The singleton corpus was frozen before implementation, with later present-word holdouts and exact tool-build provenance retained separately. Draft17/contract16 and the current Core review remain unchanged.

Surface implementation-status update: S-RESULT-005 admits exact-error scalar postfix propagation, including error zero, local snapshots, short circuiting and callee-local returns. S-LIBRARY-001 implements an experimental checked Core word-library binding using existing bodyless declarations and a CLI-selected dependency. Named input mapping, value snapshots, per-exit domain guards, relative imports and foreign-authority limits are explicit. General resources and cleanup remain pending. Both additions use candidate grammar already present and existing Core instructions/ABI; there is no migration or change to shared Core observables, so draft17/contract16 and the 546bcb0b/125-path review are retained. Evidence retains its actual source bases; this editorial compatibility conclusion is not a native-refinement theorem.

Core's opt-in `export-local` command packages existing typed C entries into one translation unit with internal wrappers, distinct private names and foreign grants for each source group. Combined admission checks wrapper/provider collisions and shared provider prototypes before emitting C. Optional `--host-prototypes` validates prior host declarations during C compilation; full prototypes and strict-prototype checking remain host obligations. VC-013 documents both modes and the host trust boundary in both references. The source language, admitted values, existing external ABI, ordinary outcomes and grant policy remain compatible, so draft17/contract16 is retained without migration. This packaging change leaves Surface emission and its query/binding/cleanup boundaries intact; the Surface implementation-status update above retains its separate replay provenance.

The source review targets integration `546bcb0b6e7fb2acaf9f367ee403e7b966256b72`, composing corrected donor `e743b91feae8b03397de0d90f0337da244e05efe` over public `baca86ff`. Six native-local postimages match the donor; `Native.lean` additionally retains the public `RemainingPlan` import. The public byte-order library and complete Surface source/checkpoint are preserved. `RemainingBounds` still exposes the reference proofs, and default Lake/Audit roots retain them; the selector moves to `RemainingPlan` without changing the checked language or host ABI. All 123 earlier source identities remain in order; `CLI/LocalExports.lean` and `RemainingPlan.lean` bring the inventory to 125. The 52 registered fixtures, source grammar and connector status remain unchanged. Ordinary external/owning comparisons and configured consumer checks retain their own source receipts; this companion adds no native replay, timing result or general C-refinement proof.

Editorial tooling update: Surface `core-api` now consumes the existing checked public/lexical projection. Both VC-012 references link its independent query evidence. That query-only landing retained the existing shared contracts, source grammar, connector status and `feaf33a6` Core review pin; it added no generated resource lowering. The original `bfe19d5` cross-module order expectation is retained in history and corrected separately in `f9273eb` to the established entry-first order. All formal/occupancy/loan facts remained unchanged.

Core exposes the checked typed-storage declaration interface through Lean and JSON. Public and entry-file lexical views use the same whole-program check and name scope as compilation. VC-012 records original source names, resolved formal types, generic bounds, declared parameter order, returned-loan roots and entry/ordinary-exit occupancy. Module order is entry first, then depth-first first visits; shared/cyclic imports appear once. Source failure anywhere in the linked program prevents an interface result. Nominal identity and permitted readable fields remain distinct from representation access and host execution authority.

Ordinary-exit masks do not select a finalizer or describe trapping paths. The nominal resource flag is not recursive disposability; inferred generic disposal requirements and fault effects remain outside the projection. Complete lowered clients still require Core admission. Surface receives these as available Core facts for its next adapter gate, with no new imports, resource lowering, automatic cleanup or cancellation/protocol policy.

The declaration-query review targeted public `feaf33a6c9f008394dba0b200e967c630f9ee4bb`, including the separate one-import SystemOps narrowing. All 121 prior source identities remained in order; Declarations and its JSON tool brought the inventory to 123. The producer's fresh public query build and both-view fixture checks retain their exact scope; source-native observations remain at their original b5aed77a cohort. All 52 registered Core fixtures, prior Surface status and existing evidence reports remained unchanged. That review claimed no new Sync native/proof/timing campaign or Surface adapter replay, and excluded later copy/map and held comparator/QTRLE experiments.

## 0.1-draft.16 - contract revision 15

Core compaction can open at a checked initialized-prefix position. Success retains the earlier residents and original backing/capacity; invalid positions preserve the complete frame and allocator memory. Missing or literal-zero starts retain infallible opening, while other starts require checked outcomes. Ordinary vector removal uses this cursor and explicit compaction finishing. VC-007 records the additive source admission and keeps the zero-based certificate restricted to its actual premise.

The experimental owning target adds Rust Slot companions alongside its by-value API. Invalid occupancy performs no C call or transfer; both ordinary exits commit their complete declared live sets, including partial consumption on refusal. Private typed entries can use admitted fresh output and resident opaque-input storage while raw wrappers retain preflight/staging. VC-013/016 keep placement analysis, native rendering, provider validity and arbitrary address-observing traces separate; Unpin alone is not placement-insensitive behavior. Remaining-byte certificates may remove established extent checks while preserving value-width refusal and their reachable-reference premises.

The actual reviewed source is `974aff770686f594026f70981fb2745010ceeda3`, whose complete Core tree matches qualified ea69c881 and which preserves the latest Surface query fixtures. All 118 prior inventory entries remain in order; CLI/Frontend, OutputPlacement and RemainingBounds bring the total to 121. The new positioned fixture passes source admission for 21 typed procedures, including imports. The [bounded qualification](results/core-positioned-placement.json) retains original runtime bases and current generated-product correspondence without a new broad Sync runtime, proof or timing campaign. Surface named-outcome rules/replays, resource/query admission-only facts and pending generated cleanup are unchanged. SystemOps import narrowing and the checked-declaration query remain separate source packets.

## 0.1-draft.15 - contract revision 14

Surface scalar-0 implements closed nominal named outcomes whose alternatives carry zero to two scalar payloads. S-OUTCOME-001 through S-OUTCOME-004 specify contextual construction, exact-contract forwarding, independent copies, whole-value assignment, exhaustive arm-local snapshots and declaration-order tag/payload transport with zero inactive words. A wholly nullary sum publishes only its tag. A trap publishes no output, including failure while evaluating a second payload. Selected API summaries include the ordered named result and payload domains; alternative order affects the development fingerprint.

A helper sharing an alternative name of its own outcome result now rejects with `S_DUPLICATE`; rename that helper. This breaking correction also applies to previously accepted `Ok`/`Err` Result helpers and prevents binding annotations from changing call-versus-constructor meaning. Scalar helper/domain spellings remain contextual. Other scalar/Result syntax and ABI remain unchanged. Existing candidate sum/pattern grammar already expresses this subset.

The [retained evidence](results/surface-structured.json) separates the 624-input preimplementation oracle, both call strategies and native compilers, later nine-input holdouts, original regressions and merged-Core replay. Their actual Git bases remain unchanged; equality of 122 retained Core outputs after the declaration-only fix is not a fresh native replay. This edition adds no Core instruction or source review, so the Core pin remains `65f3d55f91a0a756ce27dea7a0ec57a146ee953c` with 118 sources. Pure error-value composition establishes no resource finalization; outcome parameters, nested/resource payloads, records and generated cleanup remain pending.

## 0.1-draft.14 - contract revision 13

Core typed-storage calls admit writable sibling windows when one is a prefix and the other begins at the same resolved cut, alongside the existing disjoint literal and empty cases. Independent dynamic positions are not inferred disjoint. All parent bounds must hold before callee effects; the common preflight/callee refusal rule, descriptor restoration and visible-write behavior remain. VC-005 records this additive admission and the valid-parent/readable-expression premises of its separate loan and retained-guard results. The maintained split source checks four typed procedures; dedicated reference/native/media evidence remains attributed to its original qualified sources.

The reviewed source moves LoadRuns and ShiftRuns unchanged under Values/Optimize, preserving their Lean namespaces and theorem names. The 118-path inventory remaps ShiftRuns and both generated editions resolve the current path. The public host ABI, Surface grammar, Result-local rules and replay records remain unchanged; this checkpoint implements no Surface view or resource connector. The newer named-outcome contract update and frontend CLI review follow separately.

## 0.1-draft.13 - contract revision 12

Core adds the separate experimental `nativeOwn` admission path for explicitly granted opaque Rust values in ordinary native owners, receiver-rooted resident loans and synchronous incoming read-only bytes. `opaque NAME` has no source fields or generic parameters; only the host can bind its exact declaring module to nominal type/target geometry and disposal authority. Raw no-transfer 0 preserves all inputs and outputs, while worker Err 1/Ok 2 publish their distinct checked live sets and may describe partial consumption. Target validity, non-unwinding providers, borrowed payload lifetimes and conditional Rust thread transfer remain explicit boundaries. The [bounded component report](results/core-owning-host.json) separates original replay, retained generated-product correspondence and focused Sync checks; it adds no general native proof, application acceptance or timing result. VC-003/004/005/007/012/013/016 record the new Core path. The existing read-only scalar certificate also recognizes byte-load/store slot footprints; byte-memory effects remain observable. No Surface owning-resource connector is introduced; the separate Result-local addition below does not expand the owning-host boundary.

Typed storage also adds `clz`/`ctz` with zero yielding 64, and certified literal puts into the vacant suffix established by fresh sparse allocation. Failed allocation preserves original owners; calls and unsupported table changes discard vacancy knowledge. Ordinary deque iterators expose both ends and the remaining backing. VC-007 and VC-016 distinguish these source contracts and finite reference-history results from native rendering and historical measurements.

Surface scalar-0 adds copyable `Result[Scalar,Scalar]` locals: infer a closed contract from a call or copied local, annotate constructors, assign under identical nominal contracts, return locals and match them repeatedly. S-RESULT-004 defines independent value copies and arm-payload snapshots. Missing constructor context rejects instead of inventing the other alternative. Existing scalar functions named `Ok`/`Err` keep their ordinary call behavior outside constructor context. The source change is additive; no existing accepted source migration is required.

VC-002/VC-003 gain this bounded Surface composition. The Surface addition uses the existing Core word export ABI, custody and trap rules; the separate Core review is recorded below. Generated locals use ordinary slots without a heap object. The independently frozen `8bcdd07` corpus precedes implementation; new replay evidence must retain its actual compiler/Core base. Result parameters, nested/structured payloads, general sums, propagation and generated resource cleanup remain pending. Earlier reports and proof boundaries are unchanged.

## 0.1-draft.12 - contract revision 11

Core typed calls admit a word literal at a certified read-only `word` parameter and repeated live `word`, `f32` or `f64` inputs at certified read-only positions. A possible write on either edge, an unknown write set, a forwarded parameter or a foreign callee prevents certification. VC-007 records admission and VC-016 describes preservation on the reference machine and copying at internal C pointer boundaries. Existing Core programs need no migration. The Surface grammar, current argument-slot lowering and callable ABI stay the same. This revision records the widened Core admission under VC-007 and its modeled proof boundary under VC-016. Surface S-RESULT-003, payload-wildcard grammar and matching evidence remain intact; their recorded native replay is not relabeled.

## 0.1-draft.11 - contract revision 10

Surface's S-RESULT-003 implements exhaustive `match` on a direct scalar-Result helper call, with exactly one `Ok` and one `Err` arm. Payload bindings have their arm's nominal type and lexical scope; `_` discards a scalar payload. Only the selected arm runs, and traps bypass both arms. Scalar-returning clients may use the standalone System path; callable clients support both lowering strategies. This fills in existing S0 matching semantics without changing Core instructions, shared runtime contracts, public fingerprints or ABI, so the edition and contract revision remain unchanged. The independent matching corpus was frozen at `ac5355c` before implementation; general Result storage, propagation and resource cleanup remain pending.

Surface now implements direct `return helper(args);` for identical scalar Result contracts under S-RESULT-002. Arguments remain scalar and the call graph remains bounded and acyclic. Both inlining and shared procedures preserve the ordinary tag/payload result and propagate a trap without external output publication. This is additional coverage of candidate S0 call/return semantics under VC-003; existing source, API fingerprints, Core instructions and callable ABI are unchanged. The shared contracts and paired edition are retained. Result locals/parameters, matching, propagation and resource cleanup remain pending.

The 167-input forwarding oracle was frozen at `214d826` before implementation. The [new replay summary](results/surface-forwarding.json) records Core admission/reference execution and Clang/GCC O0/O2/sanitizers, plus wrong-tag mutation and source-edit controls. Existing constructor and scalar replays are separate regressions. The eight frozen combined operation/cleanup cases are expectations only, with no generated cleanup claim. This Surface change does not refresh the reviewed Core revision or reinterpret earlier evidence.

Core typed storage adds `compact.next_back`. Success moves the final unread owner and shortens the interval without creating a front hole. Exhaustion preserves the cursor and leaves the output vacant. Existing loans from `compact.last` exclude transfers from either end. The ordinary Vector iterator uses these rules to return a resource explicitly, consume from either end and recover its remaining vector in order. This affects VC-003, VC-004, VC-005, VC-007 and VC-016.

Core also admits disjoint literal byte windows of one parent at a checked call. Read-only windows may overlap. A pair involving a writer must have provably empty or disjoint half-open intervals, and the existing runtime bounds preflight precedes any callee effects. Variable or overlapping writable pairs remain rejected. This extends VC-005. The published draft.10 IEEE text, its reviewed `f48c20ca` evidence, the Surface Result subset and the host-pair design history keep their original scope. Neither addition changes Surface syntax, lowering or ABI.

## 0.1-draft.10 - contract revision 9

Core typed storage adds explicit binary32/binary64 scalar types, exact bit interchange and sign changes, unsigned-word/precision conversions, four arithmetic operations and explicit fused multiply-add. The ordinary checked graph, aggregates and generic storage retain their custody and refusal rules. Floating values do not gain structural key or ordering admission. Arithmetic permits quiet NaN payload choice at the producing instruction; bit transport does not. Native arithmetic entries additionally admit the thread's rounding/subnormal/exception controls before effects and restore controls after trusted foreign calls on both returns. The C ABI continues to transport words and borrowed word/byte views; no floating or owning-Rust value crosses it.

The changed Core meaning and admission affect VC-001, VC-003, VC-007, VC-013 and VC-016. Existing well-typed source keeps its behavior; `f32` and `f64` become reserved type names, so conflicting user declarations must be renamed. Surface's bounded-integer/Bool syntax, scalar-0 lowering and current scalar/returned-Result callable word ABI are unchanged by the Core floating extension. Floating Surface syntax, inference and connectors remain pending. Stable VC/SF/RP identifiers and the SSH example are retained.

Historical counterexample: the frozen `4a1b8c3` native runtime has a pending-x87 admission defect. With a preexisting unmasked x87 exception, Clang18 can emit a waiting instruction during control inspection and trap before the intended refusal; the earlier empty-state environment test did not exercise this state. The `f48c20ca7404696cc14e44456789ba74cd2b1ce2` correction checks x87 controls without a waiting instruction and masks pending exceptions before restoring foreign-call controls. Its physical regression accompanies this edition; selected overlay validation and the exact clean-build mapping remain separate records. Earlier selected passing outcomes remain valid observations of their original inputs, not coverage of this counterexample.

This interface review targets Core `f48c20ca7404696cc14e44456789ba74cd2b1ce2`, including the ordinary floating-value source from `4a1b8c3`, the separate `bc04bd8` word-width analysis and the six-file pending-x87 correction. Surface Result source and its retained reports are taken from canonical `29203fb2a41c28d49b8166a80324b22363a9a0ba`. The prior draft.9/contract8 review at `95efa0031abc7653704814b887aee0df2057ead1` and all saved conformance, source and performance records retain their original scope. Clean-build/export correspondence and selected IEEE checks are separate evidence; no earlier DefraDB product or proof is relabeled. `ScalarStep.bitOnly` is a one-step reference result; emitted C, ISA and floating-environment refinement remain trusted boundaries. The new experimental owning-Rust prototype and isolated stable-permutation API are outside this source review.

The separate `bc04bd86e179163917c8ac291be6be898eed679a` word-width analysis narrows selected shifts under proven actual-history facts while preserving 64-bit word semantics and all outcomes. It changes no public source, ABI or Surface contract. The `c2cdbd787d031bdcd1f1f0461ccd36625a343ea0` Number fixture uses ordinary bool-returning exports; its selected component checks are not stored-database execution or pending-x87 coverage. These earlier products retain their source pins; this document composition does not turn them into tests of the corrective compiler.

## 0.1-draft.9 - contract revision 8

The separate private review at `95efa0031abc7653704814b887aee0df2057ead1` also used draft.9/contract8 for `T:ord` and declaration-order field selection for `ref.cmp`. That source is included in this Core review: comparison can borrow a priority while its payload remains unsettled, while structural hashing and equality still require `K:key`. This retained private history is not a second authenticated canonical draft.9 release. Surface has no corresponding ordering declaration or connector.

Surface adds direct `Result[A,B]` returns for scalar payload contracts. Both `Ok` and `Err` are ordinary returns; a dynamic payload/input violation still traps. Callable exports publish a tag and payload only on ordinary return. Existing scalar source/API fingerprints and single-result ABI remain compatible. Selected API retrieval includes both payload contracts. Result calls/locals/parameters, general sums, matching, propagation, resources and standalone Result execution remain unsupported.

VC-003 gains this bounded connector, using existing Core named-word output admission and `runHostObserved`. Core implementation and instruction semantics do not change; its reviewed source revision stays fixed. The independent 131-input corpus was committed before implementation and is replayed through both lowering strategies, reference execution and Clang/GCC O0/O2/sanitizers. This adds no compiler theorem, production ABI freeze or token/deployment win. Other VC/SF/RP mappings and the SSH example are preserved.

## 0.1-draft.8 - contract revision 7

VC-013 corrects a stale exclusion of word spans from the typed C entry. Live read-only `span` inputs have been supported since `400976be`; the paired text now records their pointer/count transport, lifetime, alignment and alias obligations. No compiler, ABI or contract revision changes. Surface scalar-0 remains word-only and its richer host connector stays unimplemented. Existing word-span host and entry-span fixture evidence retains its original source revisions; this editorial correction does not claim a new native proof or performance result.

Core libraries may declare finite byte-layout sets. A packed-byte map can bind one or two parameters, expand the selected tags in a procedure name and emit concrete checked maps. Existing individual maps keep their original behavior. The added source admission affects VC-001, VC-012, VC-014 and VC-016. The example imports the standard library’s 16-bit little/big-endian set and runs all four input/output combinations. Duplicate tags are rejected. Surface scalar-0 and its callable ABI remain compatible.

## 0.1-draft.7 - contract revision 6

Core removes the typed-storage instruction `compact.finish`. Import the [compaction library](../../core/std/compaction.vive) and use `call compact_finish<T> cur vec -> done failed` to finish any live cursor. Code that already knows its live regions are contiguous can use `compact.close vec cur -> done retry`. A refusal leaves the cursor live and the output vacant. The checked library moves unread owners into holes and preserves their order, the backing allocation and its capacity.

This changes Core source admission under VC-003, VC-004, VC-007 and VC-016. The existing VC-005 loan rule applies to close. Surface scalar-0 emits none of these instructions. Its source, lowering and callable ABI retain their previous meaning. Broader Surface storage and resource connectors remain pending.

Generic compaction analyses now justify selected read, keep and exhausted-close
checks on actual Reference histories. Their closed control-flow tables include
both outcomes and loop backedges; unknown writes and calls discard observations.
The library separates its initial close from the exhausted close and continues
to move one element at a time. The native emitter retains ordinary typed value
assignments. Core syntax, refusal, fault, custody and ABI contracts are unchanged,
including VC-003, VC-004, VC-007 and VC-016. Surface scalar-0 uses none of these
operations and its lowering remains compatible. This is an internal optimization,
with no new Surface capability, paired contract revision or performance claim.

## 0.1-draft.6 - contract revision 5

The allocator observation boundary now preserves the returned pointer's identity while retaining real allocation requests and refusals. This is an internal native change, with unchanged Core/Surface semantics and ABI. Focused optimized/LTO, sanitizer and real allocation-limit checks are separate from the retained full conformance run; no new vector speedup is claimed.

The ordinary vector library now removes an element by taking the tail and carrying it backward through checked exchanges. Generic exchange/swap lowering transfers scalar record and descriptor fields individually, avoiding a large temporary aggregate. It preserves all original bounds guards and does not recognize or replace an algorithm. Wrapped deque growth moves the shorter ring segment into newly reserved slots using ordinary checked transfers; separate array-model lemmas establish the two resulting ring orders. The general fixed-byte-field optimization uses a proved refusal prefix while preserving original body checks and caller-visible effects. These internal changes preserve Core source meaning, ABI and Surface contracts; the paired edition and contract revision are unchanged. Native performance evidence remains separate from the model proofs.

Correction: the earlier vector and sparse helper removals relocated algorithms
into compiler-generated C. They did not meet the native-Vive implementation
goal. Packed-byte maps also bypassed their checked bodies. All three now use
ordinary instruction lowering. Historical source reviews and timings below
retain their original scope and are not acceptance of the corrected compiler.
This backend correction leaves the accepted syntax and Surface contract intact.

Core removes the `slots.reserve_gap` opcode. Import `std/sparse_gap.vive` and replace `slots.reserve_gap cells count cut` with `call reserve_gap<T> cells count cut`. The ordinary checked procedure validates the cut, reserves before moving any resident, and moves the suffix in descending order. The source is now compiled by the ordinary instruction emitter. The earlier complete-procedure C replacement and dense-vector bulk replacement have been removed, as has the separate C packed-map emitter. Allocation, storage layout and the C compiler remain trusted native boundaries.

The pair also corrects documentation of existing borrowed reference/slice results with `@parent`, immutable `ref.hash`/`ref.eq`, and the `PackedBytes` query procedures. These library results borrow their collection and cannot escape through the typed C export. Surface scalar syntax and lowering do not use the removed opcode and remain compatible; richer Surface storage and borrowed-result connectors remain pending. VC/SF/RP identifiers and the SSH example are unchanged. Historical conformance and timing records retain their original source revisions.

## 0.1-draft.5 - contract revision 4

Core removes the `buffer.insert` and `buffer.remove` primitives and their C runtime helpers. Ordered insertion and removal now compose the ordinary checked transfers in `std/owned_vector.vive`. Import that module and replace `buffer.insert vec i item` with `call vector_insert_reserved<T> vec i item`, or use `vector_insert<T>` when growth is desired. Replace `buffer.remove vec i item` with `call vector_remove<T> vec i item`. Call actuals must be distinct slots; copy an index word when it also supplies the inserted value. The public vector procedures preserve order, resource custody and refusal behavior.

This narrows accepted Core source and therefore advances the paired edition and contract revision. Surface syntax, scalar lowering and shared outcome/loan obligations are unchanged: the scalar connector emits none of the removed operations. The independent array model remains a specification, separate from execution of the Vive library. Native checks exercise the library's original-pointer, refused-growth and active-loan behavior.

The integrated reference also records sparse `slots.reserve_gap` growth used by the wrapped deque. It retains resident order and resource custody while adding vacant storage; its allocator and native boundaries remain separate from the reference-model proof. The already-published Surface private-inference changes remain in draft.4 below.

Optional Surface `emit-core-export --calls shared` now uses existing typed Core procedures. Inline remains the default after mixed native size results and unchanged complete test executables. Both paired references document argument copying, error propagation and budgets. Source semantics, ABI, edition and contract revision are unchanged. Independent callable evidence covers 393 cases with both modes; the separate sharing probe records source sizes, native text and executable sizes without claiming a deployment win.

## 0.1-draft.4 - contract revision 3

Surface adds optional private scalar parameter annotations under bounded monomorphic inference. Public parameters and all scalar results remain explicit; conflicting callers, unresolved parameters and ambiguous conversion contexts reject. Conversion constraints resolve after call/body constraints so declaration order does not choose a type. Existing explicitly typed source retains its meaning. The grammar change is additive; Core admission, callable ABI and the 20 shared runtime contracts remain unchanged, so contract revision 3 is retained.

The scalar API command can select a public function and its closed numeric-domain dependencies. It preserves a canonical contract fingerprint and validates the whole source. This reduces returned context without claiming incremental compilation or whole-agent savings. Independent standalone/native and callable Rust tests cover the expanded inference corpus. The six-task source probe remains development evidence, below the minimum 2x floor; it is not a language-efficiency acceptance result.

## 0.1-draft.3 - contract revision 3

Core source admission now rejects two explicit states of one frame that select the same live fields, including reordered fields and unused declarations. This narrows previously accepted source, so the paired edition and contract revision advance. Migration requires removing a redundant structural alias or using an admitted nominal resource family for distinct protocol phases. One explicit full/empty alias, implicit layouts and raw cleanup remain legal; the rule does not enforce terminal actions or dynamic instance identity. Surface grammar and implemented connectors are unchanged, and all VC/SF/RP identifiers remain.

The former `same-shape-protocol-gap` fixture is superseded by `duplicate-frame-state-layout`, an exact-diagnostic negative using the original library. `structural-frame-cleanup` is a positive control that performs raw cleanup, reacquires a value and calls an implicit-full finalizer without a transition; its saved marker must be 73. Historical accepted runs remain evidence for their recorded revisions. The separate `051e391` nominal equality/admission proofs retain their original scope.

The `81a08fc` review adds typed `owner.grow` and `slots.reserve` under the existing reserve/outcome/loan contract. Old values and sparse occupancy survive growth, added cells are zero or vacant, and refusal retains storage. Existing source behavior, public ABI and Surface syntax/connector coverage are unchanged, so the edition and contract remain draft.3/3. The shared gate includes the committed 27-case relocation/refusal/active-loan suite. The `3241bcf` fork-outcome study is separately linked: its exact-state recovery result and two-bit native prototype introduce no production fork instruction or ABI.

The `c603729` call-window feature, merged with growth at `638a6b4`, adds temporary `view[offset,count]` byte actuals. Bounds preflight precedes transfer; a shared refusal edge must admit both preflight and callee refusal states. Parent permissions, complete descriptor restoration on normal return, and full-parent host admission remain explicit. This additive syntax does not change prior calls, the C ABI or Surface syntax/connector status; draft.3/contract3 remains. The shared gate exercises the reference window/PNG driver and guarded native sanitizer/rejection suite.

## 0.1-draft.2 - contract revision 2

The Core target now documents typed word and byte views, explicit resources and recursive disposal requirements, scoped read references, indexed moves, structural ordering, stable sorting by a key with an independent payload, and bounded pure-word native tabulation. Typed hexadecimal operands and additive exit lists remain separate from the ordinary System grammar. The byte-view C entry has explicit interval admission, partial-write and host-lifetime boundaries; typed references do not cross that ABI.

Surface grammar and semantic contracts are unchanged. Its host-target description identifies the separate Core C route, while automatic Surface lowering remains unimplemented. All VC/SF/RP identifiers and the SSH worked example are retained. A sealed library receipt does not close the generic same-shape protocol gap. Native and library optimizations retain their own proof and measurement boundaries.

Source review records now use Git revisions and reviewed file paths instead of custom source hashes. The spec and browser runners no longer hash source or assets. Generated-document parity, grammar/link checks and functional fixtures remain. Historical measurement reports retain their original provenance; no old run is represented as a new conformance run.

The subsequent `86c2fde` review adds the implemented synchronous `mutbytes`-to-`bytes` call admission to VC-005. Repeated actuals require exclusively read-only formals; normal success or refusal restores the caller's original access without a backing copy. The existing shared-read/exclusive-edit contract, host ABI and Surface grammar are unchanged, so edition and contract revision remain the same. The independent replay covers eight Rust-owned buffer cases with Clang and GCC (16 native calls), including refusal, prior writes, result canaries and post-return access. The shared conformance manifest includes accepted read reborrowing and rejected mixed reader/writer aliasing.

The `9dcc5f5` review documents the bounded shrinking-window analysis and its reference-interpreter theorem in VC-016. Source, grammar, outcomes, ABI and Surface obligations are unchanged, so no companion semantic change or contract revision is needed. Independent source/emission mapping carries 7,320 native and 80 reference invalidation observations to that commit; those checks are distinct from the earlier full spec conformance run and from performance measurements.

The `b4877e0` Core review adds literal-table and packed-byte map declarations plus checked `divmod`. Tables preserve their input on an out-of-range lookup; maps distinguish preflight refusal from a completed output prefix; division reads both inputs before either destination changes. These are additive Core profile forms under the existing outcome, loan and backend contracts. Existing source meaning and the host ABI are unchanged. Surface grammar and automatic lowering remain unchanged and pending. The expanded conformance run at that revision passes all 19 fixtures, 23 bounded sum inputs, two native storage programs and four Rust-host inputs. Fresh Chromium checks cover both generated references in both themes at four viewport widths, plus reader, keyboard, clipboard, motion, print, no-JavaScript and local-file flows. Earlier reports remain in Git history.

The `20ea3c0` review documents multiple named C word results, captured and in-place byte maps, and `u24le`/`u24be`. C output pointers follow formal declaration order and are published together only on success; byte writes retain their existing partial-write policy. Maps copy the original captured word for each element and preserve an unprocessed element on refusal or fault. Existing single-result signatures and source forms retain their meaning, so the shared outcome/loan contract and edition remain unchanged. Surface's target description is updated without adding Surface syntax or claiming a connector. The conformance cases exercise captured 24-bit maps and the existing named-output reference/native suite.

The `893b6bc` review adds private host-authorized synchronous word-only foreign leaves, packed byte reads and explicit-width sign extension/arithmetic shifts. It also records the `90b92d2` common-limit fallback placement. Existing operations and shared outcome/loan contracts retain their meaning, so the edition and contract revision remain unchanged. Surface's target descriptions are updated; its grammar, numeric semantics and automatic connector remain unchanged and unimplemented. Conformance reuses the packed-read and signed-word suites and adds declaring-module admission, C object compilation and reference-rejection controls. Foreign provider behavior remains separately validated.

The `8b17054` review adds packed byte writes with complete-field and unsigned-value preflight, retaining earlier writes if a later operation refuses. The shared element encoder and public little-endian byte-I/O helpers preserve their existing outcomes. Conformance now exercises the packed-write reference/native suite. The second frozen authoring pilot is recorded as development evidence, without a Surface implementation or whole-task token claim. Existing contracts and the paired edition remain unchanged.

The canonical `0aef7a7` scalar connector is reconciled with the newer Core target and contract revision 2. Core implementation and the existing Core fixtures are preserved. Source-map metadata and integration records use source paths and Git revisions instead of source or binary hashes.

Clarify that non-chaining applies within each comparison precedence level; grouping makes nested comparisons explicit. The executable scalar parser enforces this grouping requirement.

Implemented the scalar-0 development profile: a Python Surface parser/domain checker, bounded acyclic lowering into generated System Core source, independent source/oracle checks and full-flow Core/reference/native tests. Source semantics are unchanged; the new edition records implemented subset coverage, limits, development commands and evidence. Broader S0 remains a candidate.

Both references now identify the scalar connector and its private terminal trap transport, bound-input standalone entry and observed native output. Core implementation files and the reviewed source inventory are unchanged by the connector; the review revision advances from `8b17054` to `22ab1d4` to include the additive resource library. Model/native proof boundaries and the general protocol phase/instance gap remain intact. Independent mathematical/literal oracles, source edits and isolated lowering mutations guard against self-confirming tests. No token-efficiency or production binary-size gain is claimed.

The shared checker requires passing scalar integration evidence with Git provenance; CI runs source rejections and actual Surface → Core admission/reference → native `-O0`/`-O2`. Missing tools or stages cannot pass. Runtime semantics and the 20 shared VC contracts retain revision 2; this is a new documented implementation profile, not a breaking language change.


The `f9e378b` Core change adds a final standalone `?` to fallible typed-storage instructions. It elaborates to the existing checked ordinary error return, preserving source-local ownership diagnostics, fault behavior and the requirement for a success successor. The paired references distinguish this form from candidate Surface `Result` propagation and required scope cleanup; scalar-0 syntax is unchanged. Existing outcome and custody contracts retain revision 2. The shared conformance harness includes the committed propagation fixture and its independent native allocation/disposal and rejected-exit checks.

The `7124ab6` Surface change adds `emit-core-export`, which lowers the existing scalar-0 language to Core's direct-word callable entry. Runtime inputs preserve domain guards, and scalar traps return false without publishing the result. Both references and VC-013 now identify this bounded connector; resources, borrowed host views and traversal remain pending. Core's implementation, host ABI, contract revision 2 and the Surface source grammar are unchanged. The callable test is included in the existing Core/Surface CI job.

The `6ca1966` Core refactor shares exit occupancy between checking and emission and proves which initially vacant formal indices are written, in declaration order without duplicate indices. The emitter uses that list; provider initialization and physical pointer aliasing remain outside the proof. Existing source behavior, host ABI, Surface connector coverage and contract revision 2 are unchanged. The mixed true/false provider fixture is included in shared native conformance.

The `2d2beff` review records private checked-fallback word copies and the shared per-exit write-footprint proof. Selected live words retain their exact reference-machine value and occupancy; passed call arguments and unknown operations stay by reference. Public signatures, source semantics, refusal and cleanup obligations, Surface connector coverage and contract revision 2 are unchanged. Conformance adds the caller-observing interleave fixture; native refinement and performance remain separate.

The `051e391` review adds exact recursive type-equality and named-argument admission proofs, with the resolver slot-list premise and exactly one actual occurrence. The pending-read library uses two phantom `ReadJob` phases. Existing typed admission behavior, family-wide disposal, native ABI, Surface connector coverage and contract revision 2 are unchanged. Matching and mismatched nested-phase fixtures exercise the public checker; the separate ordinary System frame gap remains observed.

## 0.1-draft.1 - contract revision 1

Initial paired Surface S0 and Core C0 reference, reviewed against published Core `890b83c3fca094e27f3a068ed9e2498235c3391a`.

- Surface S0 supplies a concrete candidate grammar: keyword-free function declarations, `:=` bindings, explicit boundary access, domain contracts, compositional results, resource scopes and structured tasks/traversal. These are review/authoring candidates, not a production syntax freeze or an implemented frontend.
- Core C0 documents ordinary System/linked resources, the separate typed-storage source route, public read-only Rust-host export and the traversal Plan API without merging their value universes or proof boundaries.
- Twenty shared VC rules connect meaning, outcomes, custody, validity, effects, concurrency, host admission and compiler/runtime obligations. All 42 retained features and 24 resource profiles remain mapped; the full SSH worked example is preserved.
- Generated HTML editions share the approved Yuzu identity, navigation, local search, theme controls, code copying, printable layout, diagrams and a conceptual GIF with a static alternative.
- Static parity/source-drift checks and public Core conformance fixtures make future updates reviewable. The numeric counterpart is hand-authored, not generated by Surface. Automatic source-to-Core connectors, the half-token authoring result and full application parity remain pending.

Compatibility impact: this edition introduces documentation and acceptance fixtures. It does not change Core semantics, its implementation, the root numeric frontend or public CLI routing. Earlier syntax research remains available as controls; S0 does not silently replace it in an executable.

Interface review at `53a13955a1a7b807971545ec61e10f88496dbc81`: Reviewed derived checked key procedures and template invalidation, allocator-refusal preservation, and the generic same-shape protocol phase/instance source gap at 53a1395; both specs retain their distinct implementation/proof limits.

Interface review at `491013d565a2f0d0748383d7e9bf9839ec1ea008`: Reviewed the only Core interface delta since 37b7edc: 86c2fde synchronous readonly byte reborrows in Check, Native and ByteRanges, with independent admission/source review and 16 Rust-host calls. Surface lowering remains pending; earlier full conformance and browser reports retain their original revision.

Interface review at `0c0cdc66b5924646aefc5bfbabba20766f7b03c0`: Reviewed 9dcc5f5 shrinking-window selection, invalidation and original-interpreter load theorem, with independent final-source/emission mapping for 7320 native and 80 reference observations. Added its four proof modules to the source inventory. Semantics, Surface lowering and ABI remain unchanged; performance and full spec conformance retain separate evidence.

Interface review at `b4877e0aa9ad4ccb40dd8fea65523ec38ac84eb2`: Reviewed b4877e0 additive literal-table, packed-byte map and divmod syntax, admission, reference behavior and native boundaries. Added their three implementation modules to the source inventory. Existing Surface grammar and lowering remain unchanged; independent runtime checks are recorded separately.

Owner clarification after `d3a8741`: 2x token efficiency against idiomatic direct Core is the minimum acceptance gate, with continued improvement beyond it and failure-inclusive task accounting. Updated Surface VC-019 and SF-042, the active plan and agent context. Core VC-019 was reviewed: its checking/runtime rules remain compatible and unchanged; this is an evaluation-policy clarification, not new language behavior, a measured result or a connector. Edition and contract revision are unchanged.

Interface review at `be7b505fd931064fb41bbf931c401ee5309db69f`: Reviewed the 423cbc8 conditional byte-call loan theorem, positional resolver connection and unchanged admission behavior. Added ByteCalls to the source inventory. Type substitution, execution restoration, host provenance and native refinement retain separate evidence; Surface lowering and the paired contract revision remain unchanged.

Interface review at `20ea3c0f0de6dcbbef9d59783f8d16520565b515`: Reviewed 20ea3c0 named C output ordering and transactional publication, captured/in-place byte maps and exact three-byte layouts. Existing source forms and shared outcome/loan contracts are preserved; Surface syntax and automatic lowering remain unchanged.

Interface review at `4026d0cb3227ce8b2f9342dbdb1a0f324e0b8fb7`: Reviewed 4026d0c bounded word-range selection, ordered call restoration, conditional reference load/store theorems and outlined checked fallback. Added four proof/analysis source paths. No source syntax, host ABI or Surface semantic change; native rendering and pointer validity remain separate.

Interface review at `893b6bce08020fab51b496c7eb940a475c671154`: Reviewed 893b6bc host-authorized foreign leaves and origin-only export theorem, 90e packed reads and explicit signed widths, and 90b common-limit fallback placement. Existing System and shared outcome/loan contracts remain unchanged; Surface syntax and automatic lowering remain pending.

Interface review at `8b17054568884c59327fb4783a243229bf1a2937`: Reviewed 8b17054 packed-write full-field/value preflight, unchanged map prefix and host publication rules, and the public byte-I/O substitutions. Added the frozen PNG authoring pilot as development evidence. Existing contracts and Surface grammar/lowering status remain unchanged.

Interface review at `22ab1d4e7fcbca6657689faf010846a3a2f2398c`: Reconciled scalar-0 with Core 22ab1d4: retained packed reads/writes, signed words and host-authorized foreign boundaries; reviewed the additive pending-read library without changing the host ABI.

Interface review at `1aba5507d04a2a4c6fb9ecc942bb5b6199386a90`: Reviewed f9e378b ordinary refusal expansion and ownership/source-location checks; System grammar, runtime IR, native ABI and candidate Surface Result cleanup remain unchanged.

Interface review at `2f0c2e781b2e74c36832da5cae25713644d934a9`: Reviewed6ca1966 shared exit occupancy and proved foreign write indices; original formal positions/order, provider initialization, physical aliasing and Surface connector boundaries remain distinct.

Interface review at `f290abc1ce047d1541a5772fc5ab05ec6c35dcdc`: Reviewed 2d2beff shared per-exit write footprints and immutable-word private fallback selection; exact reference slot value/occupancy, caller-visible effects, public ABI and native-renderer boundaries remain distinct.

Interface review at `051e391b4098a276e6cff090e777c8c8b8c4e9ea`: Reviewed 051e391 recursive nominal equality, resolver-list correspondence and exact-one named argument theorem; typed phantom phases, family-wide disposal, provider behavior and the ordinary System frame gap remain distinct.

Interface review at `6cfe1c8ec2e8cc26e7b5e790e1710c023db8292e`: Reviewed 6cfe1c8 duplicate explicit frame-layout admission and its exact Nodup theorem; implicit layouts, structural cleanup, typed nominal resources and general lifecycle duties remain distinct.

Interface review at `81a08fc8ff42e8685a3df69457408d98a47f12b6`: Reviewed 81a08fc typed owner/sparse growth preservation, no-op/refusal and active-loan admission; mapped 3241bcf fork-outcome study separately from production behavior and ABI.

Interface review at `e175bca5e48054faf07884c15918b841f8dfd3d3`: Reviewed checked call-scoped byte windows at 638a6b4, preserved with growth and paired notes in e175bca; bounds/parent-loan proofs, preflight/refusal agreement, descriptor restoration and unchanged host ABI retain separate native/foreign limits.

Interface review at `73121b07bbf2f9758f909da1c0c7fe2ca1d6281c`: Reviewed named private-field read grants and call-site bounds specialization through 73121b0: per-hop visibility and loan limits, interpreter-prefix and arity premises, window invalidation and unchanged public ABI remain explicit; native and model evidence stay separate. The additive Core field modifier and internal optimization preserve draft.3/contract3; Surface syntax and richer connectors remain unchanged. Added resident-key and call-bounds fixture/suite coverage.

Editorial study link: the later `JoinPlan` prototype at `08ad40e` is described separately from the recorded `73121b0` production interface. Its common-world, ordinary-return premises and open fault/progress/C-refinement boundaries do not change the paired contract or the retained conformance checkpoint.

Interface review at `11856142f2e19ec2d7a5d629bc727082545fe40a` joins the accepted `31769c3` reverse-map source and the separately scoped `08ad40e` JoinPlan study. Separate-output maps may visit source elements in reverse order while writing forward; element byte order, captured-word copying, whole-range preflight, completed-prefix effects and existing alias rules are explicit. The mirrored-index theorem has bounds premises and is distinct from reference/native replay. The mandatory conformance suite adds the reverse-map fixture, reference checks, source rejections and native/portable-endian sanitizer runs. Surface syntax and its scalar connector are unchanged; draft.3/contract3 is retained. The reviewed source inventory now includes the study and its open-heap emitter without treating the study as production fork syntax.

Interface review at `6ce35bb5c2fc510c49438710ac50897a11f8e7c4`: Reviewed 6ce35bb5 removal of buffer insert/remove primitives in favor of ordinary Vive vector procedures, exact adjacent-element loop recognition and guarded native bulk movement. Existing outcome, ownership, loan and host ABI obligations remain; Surface scalar syntax and lowering are unchanged. Full focused and paired conformance run recorded separately.

Interface review at `3461392f658eb9c13a073c65d6c3a49db9bb3f07`: Reviewed the combined vector-library migration, retained slots.reserve_gap admission and resident-order semantics, and Surface private inference. The source merge preserves both histories; vector opcode removal advances the pair to draft.5 / contract 4. Focused and full conformance results are recorded separately.

Interface review at `6b277ab05bb84193172d09226f59c34032da5198`: Reviewed shared `slots.len`, `slots.capacity` and `slots.has` admission and deque/list resident reads from `a46290d`, composed with the vector/reserve-gap changes. Observations retain the existing read-loan and mutation rules. Surface scalar syntax, lowering and the shared contracts are unchanged, so draft.5 / contract 4 is retained. The source record advances to the final merge; existing conformance and timing reports retain their original measured revisions.

Interface review at `9cb3d395b4194e9e315d4c346cbbea9584df09b9`: Reviewed ordinary sparse-gap library and exact complete-procedure recognition after removal of its dedicated C runtime helper; generated bulk movement preserves the checked reserve/refusal and resident-custody behavior. Reviewed collection-rooted reference/slice result admission, immutable key reads and PackedBytes byte-query libraries with unchanged Surface scalar lowering. Native correspondence and performance evidence remain separately scoped.

Interface review at `fc13a806f2e139e56b1dc24483f4a70fee47eedb`: Removed dense-vector and sparse-gap algorithm replacement and whole-map C emission; all now compile checked source bodies through ordinary lowering. Renamed primitive byte IO module, retained general analyses, and documented remaining native runtime algorithms explicitly. Historical C-substitution performance does not establish current performance; Surface scalar syntax and contracts are unchanged.

Interface review at `fc5d5d5307b5efda65744ae73528238c06740a34`: Reviewed generic field-wise exchange lowering and ordinary vector/deque source, including complete descriptor custody and unchanged bounds guards; reviewed general BytePrefix refusal proofs. Core and Surface syntax, ABI and contract revision remain unchanged.

Interface review at `fcd03b2592fad1efa7be52eaed414321a0296f8d`: Reviewed allocation-result input-only assembly against the prior boundary, preserving pointer identity and observable requests/refusals. Independent Clang/GCC O2/O3/LTO, sanitizer and real-libc memory-limit checks pass; Core/Surface semantics and ABI are unchanged. Prior full conformance remains attributed to its recorded source.

Interface review at `bd01da5f38a3a80228766e9cd4baabfb79b5a61e`: Reviewed the typed-storage close and custodied failure edges introduced in 5b452f9, the ordinary library and sequence proof updated in ee5b2b1, and the multi-export driver introduced in d802ce3. Surface scalar-0 and its ABI remain compatible.

Interface review at `941042fba85e33f7236c38ab817157e5b30e6892`: Reviewed 941042fb generic cursor bounds/vacancy/exhausted-close certificates on actual Reference histories, ordinary Native transfers and checked compaction control flow. Source admission, custody/refusal contracts, ABI and Surface scalar lowering remain unchanged; C rendering and performance retain separate validation.

Interface review at `0ff5c79f729af36cb0b3a3c0942aafb8c26d537e`: Reviewed the finite layout-set parser and mapper expansion at e7c2ebc4, the standard endian sets and their ordinary map elaboration. Paired source pin 0ff5c79f includes the previously reviewed cursor certificates and changes no reviewed implementation file relative to 941042fb. This additive Core grammar preserves existing map outcomes, the callable ABI and Surface scalar lowering.

Interface review at `f48c20ca7404696cc14e44456789ba74cd2b1ce2`: Paired Core f48c20ca source review: explicit ordinary f32/f64, one-step reference limits, corrected no-wait x87 admission/foreign-return restoration, borrowed ordering and bc04 word-width analysis. Surface Result text and retained evidence are preserved from canonical29203fb; prior 4a products and the pending-state counterexample keep their original scope.

Interface review at `09780e9c6eed3e48d77e61c908e5b72869180153`: Reviewed the combined typed-storage implementation at this Git revision. The ordinary generic cursor moves (eab7bf7/c74817e) and nonoverlapping literal byte-window check (adfb933) retain their scoped proofs and tests. The earlier f48 IEEE and 29203fb Surface Result evidence keep their original revisions. Existing resource-heap and hash-set library changes retain separate custody and timing evidence.

Interface review at `2b98052010ceaf22573f4709eefd0fded2b18b48`: Reviewed the merged emitter manifest, System and layout imports, shared word parsing and successor edges, Rust-host line diagnostics, and structural-hash pipeline. Surface grammar, custody contracts and host ABI remain unchanged; the pair keeps draft.11 / contract 10. Existing owner checks remain finite evidence, with no new native-refinement or application-performance claim.

The reviewed source layout keeps the fixed C generators under [`core/tools/emitters`](https://github.com/vive-code-lang/vive/blob/2b98052010ceaf22573f4709eefd0fded2b18b48/core/tools/emitters/HostMain.lean), the System implementation under [`Vive/System`](../../core/Vive/System/State.lean), the FIFO and host models under [`Vive/Channels`](../../core/Vive/Channels/Model.lean) and [`Vive/HostLanguage`](../../core/Vive/HostLanguage/Model.lean), and the original scalar suite at [`core/bench/kernels/RESULTS.md`](../../core/bench/kernels/RESULTS.md). These moves retain the existing source-interface inventory and shared contract revision.

Interface review at `cc1ef91f70808446c7725f2015cb5a3cb8906d27`: Reviewed concrete procedure traversal and the parser/frame split at the actual merged source. The parser, frame and SystemBank definitions retain source behavior and diagnostics; all 101 prior interface paths remain, with three added dependencies. See [Parser](https://github.com/vive-code-lang/vive/blob/cc1ef91f70808446c7725f2015cb5a3cb8906d27/core/Vive/Frontend/Parser.lean), [Frames](../../core/Vive/Frontend/Frames.lean) and [SystemBank](../../core/Vive/SystemBank.lean). Surface S-RESULT-003, payload-wildcard grammar and matching metadata remain intact at draft.11 / contract 10. Matching replay remains recorded at its actual 2b980520 source; this interface review adds no native-refinement or application-performance claim.

Interface review at `99f2b5300abbb5f93efffb88bdea4183cc3ec380`: Reviewed the actual merged scalar-call admission and both-edge slot certificate, private literal initialization, repeated-scalar C objects and finite reference/restoration lemmas. Added [ScalarInputs](https://github.com/vive-code-lang/vive/blob/99f2b5300abbb5f93efffb88bdea4183cc3ec380/core/Vive/Values/ScalarInputs.lean) beside the retained proof and checker dependencies, preserving all 104 prior sources. Draft.12 / contract 11 records VC-007 admission and VC-016 proof boundaries; current Surface emission, matching grammar, host ABI and recorded replay revisions remain unchanged. The prior parser, traversal, byte-map and missing-profile diagnostic reviews are included. No new native-refinement or performance claim.

Interface review at `942f474adacdc992c3bf7bb713e262c7f8c7af60`: Reviewed the actual published owning+9800+Surface join at 942f474a. Core review includes nominal owning grants/disposal, distinct no-transfer and worker outcomes, synchronous bytes and receiver loans, reachable floating-control refusal, scalar byte-access footprints, indexed reachability, entry-scoped table diagnostics and native proof imports. Typed clz/ctz, certified fresh literal puts, checked shift loops and ordinary deque iteration retain their separate reference/native boundaries. All 105 prior sources remain, with six owning and seven storage/library dependencies for 118. The combined draft.13/contract12 preserves the published Result-local rules and their actual 6362fac replay provenance, prior matching reports and theme. Four named maintained admission cases pass using the qualified 69631105 compiler whose non-specification Core postimages match this published source. No new broad runtime, sanitizer, application, refinement or timing claim; adjacent dynamic windows remain a later source review.

Interface review at `65f3d55f91a0a756ce27dea7a0ec57a146ee953c`: Reviewed exact source 65f3d55f, the prepared source-only join over published 0ea258e0. It retains published adjacent-window source 154530a8, fresh-slot/bit-count, owning floating refusal, byte effects, table preparation and proof imports. Both optimizer bodies are unchanged R100 moves; Native differs only in their two import paths, and the current ShiftRuns inventory/link moves with them. All 118 source identities remain represented by one path remap. Draft.14 / contract 13 records structural matching-cut sibling admission, retained non-prefix guard premises, unchanged refusal/restoration boundaries and the existing split source fixture. The qualified dfd09d1d checker accepts its four procedures; retained owner R100 output comparisons cover 18 identical C files, without a new Sync compiler or runtime campaign. Surface Result-local rules and their replay at 6362fac retain their original provenance. The newer named-outcome contract update and CLI extraction are separate checkpoints.

Interface review at `974aff770686f594026f70981fb2745010ceeda3`: Reviewed exact publisher source 974aff77: complete Core tree equals qualified ea69c881. Reviewed positioned compact.open admission, exact refusal/custody model, ordinary vector_remove and zero-start certificate restriction; private typed output placement, resident opaque inputs, additive Slot occupancy/partial-Err API and provider/address-observer limits; RemainingBounds reachable-reference extent/load/value-refusal results and native guard wiring. Retained all 118 prior paths in order and added CLI/Frontend, OutputPlacement and RemainingBounds for 121. Current CLI split and KeyLower tail traversal preserve their scoped interfaces/owner qualifications. The qualified ea69 tool accepts the positioned fixture (21 procedures including imports); original runtime/product/timing records keep their actual bases. Draft16/contract15 changes no Surface lowering or cleanup, preserves current query fixtures and resource active_work, and excludes SystemOps narrowing and checked-declaration query candidates.

Interface review at `feaf33a6c9f008394dba0b200e967c630f9ee4bb`: Reviewed public feaf33a6: checked Declarations API and JSON tool, shared Check/IR visibility predicates, one-pass checker/name bindings, public and lexical shadowing, entry-first depth-first source order, nominal/readable-field projection and conditional ordinary-exit occupancy. Read all nine query paths and the separate SystemOps import substitution. Preserve all 121 prior inventory entries and add Declarations/tool for 123; all 52 existing conformance fixtures and prior evidence reports remain unchanged. Producer public query build22 and both-view13-formal/39-bit controls retain their scope; native observations remain at original b5aed77a. No new Sync native/proof/timing or Surface adapter campaign; finalizer, fault, disposal, host authority and whole-client admission remain explicit. Later optimizer and held whole-algorithm experiments are excluded.



Interface review at `546bcb0b6e7fb2acaf9f367ee403e7b966256b72`: Reviewed complete546bcb0b over publicbaca86ff and corrected e743b91f: six native-local donor files match; Native differs only by the retained public RemainingPlan import. The public proof split, byte-order library and complete Surface source are preserved. Manual five-production-path and successor review covers isolated module grants, C namespaces, provider compatibility/deduplication, C11 host-prototype assertions and their separate strict-prototypes obligation, no partial stdout and the per-origin renderer theorem. Retain draft17/contract16, all123 prior identities plus CLI/LocalExports and RemainingPlan for125, RemainingBounds proofs and all52 fixtures. Owner runtime records remain separate; no new Sync native, timing or general C-refinement claim.

Interface review at `2b0de086525f0bc47712ed31982eecf8e249d5ee`: Reviewed exact2b0de086 over publicdc277 and standalone46f1346d: all nine forwarding donor postimages and latest Surface bridge/checkpoint preserved. Read ScalarInputs closed formal discovery, Run plain-window preparation, ScalarForwarding actual-history value and occupancy preservation on both ordinary returns, retained WordInputs, and all four new Compaction/ResultRanges/ScalarForwarding modules plus intervening Syntax/Native selectors. Review129 paths retaining all125 prior entries and52 fixtures. Draft18/contract17 records additive Core admission; ABI, foreign grants and current Surface syntax/lowering remain unchanged. Owner qualification retains original exact-source scope; no new Sync runtime, Audit, timing or general native-refinement claim.

Interface review at `0f3a1722a27fe80e9c5897ac20e5e9ea4289b377`: Reviewed exact0f3a anchored/scalar/lookup/bounds composition: Check/IR/Syntax/ScopedRecords/Declarations/HostOwnedExport, all seven affected library diffs, remaining-byte plan/proof and owning-worker selection, plus declaration guides and four bounded model/reference files. Exact-view parent identity, both-exit occupancy, nullable nominal anchors, scoped formal sources and freestanding owning-export denial are distinct from ABI/provider/refinement obligations. Preserve129 prior entries/order and52 fixtures, add10 inspected paths and2 focused conformance rows. D19/C18 keeps D18 scalar forwarding and existing Surface bridge/checkpoint; no new broad Sync native, Audit or timing campaign.

Interface review at `1270a56400ef3e03dba6d2a4e765830994253e7a`: Reviewed exact1270 source: Std.Model extraction, token slicing, bounded slots.find with exact provider reservation, C11 destructor symbols, fixed-byte extent certificates, ordinary population count and shared/consuming LinkedList iteration; preserved139 prior paths,54 fixtures and38e Surface owner/singleton scope.

Interface review at `0d59509095580b7537b4aa3f92d2051fffbc61e7`: Reviewed composed0d595090: non-spec Core equals qualifiedaac0; all Surface9b compiler and later8e documentation/data/fixture postimages preserved. Direct trusted C retained-word admission, selected foreign return projection and caller restoration, status-only host results/void prototypes, whole-graph hidden receiver qualification and conditional access model are distinct boundaries. Verbatim machine extraction verified against original Run; host driver retained. Preserve152 prior source objects and57 fixtures; add9 inspected paths and1 direct-foreign admission row. D21/C20 preserves outcome-input/S-OWNER/singleton rules and original evidence/profile provenance. Shared composed qualification reused; focused bridge and reader checks only, no broad native/Audit/timing claim.

Interface review at `b899412ceeaf7010d9c3094db86c63e9364e9502`: Reviewed exact b899 composition after public S-OWNER handoff: all19 Core and31 Surface postimages preserved. StoredWord closed unsigned upper bounds discharge only justified store value-width tests; joins, mutation/call invalidation, reachable-reference value/store equations and independent address/native trust boundaries reviewed. Read the shared RangeHistory extraction and full targeted harness/words fixture. ByteLayout six definitions move verbatim with explicit consumer imports. Preserve161 prior inventory objects/58 fixtures, add6 reviewed paths and1 admission row for167/59. Retain D21/C20 and all S-OWNER-002/evidence/profile/progress state. Separate ae384 and3af owner qualifications retained; no new composed runtime, Audit, broad browser or timing campaign.

Interface review at `8c8a9d89ce1eaacb0ff9aa3389e69d6728990290`: Reviewed exact8c8a composition of qualified43d8 Core and public3ac S-OWNER003. D22/C21 specifies private anchored field wrappers, exact direct projection identity and join forgetting, internal anchorField privacy, infallible 64-bit sparse occupancy masks and exact provider reservation. Reviewed BTreeSet ranges, grouped map iteration and closed signed-product arithmetic/reachable-reference boundaries; no new Surface anchored/container lowering. Preserve all167 prior source rows and59 fixture rows; append18 inspected paths and4 focused admission/refusal cases for185/63. Preserve incoming S-OWNER003, implementation/profile/evidence metadata and original qualification source scopes. One bounded GCC13 retained/base+guard replay uses existing43d8 tools on8c8a Surface; no compiler build, Audit or timing.

Interface review at `7a19ccbd7decb5da5a29138df4809650a6aff026`: Reviewed the six-path a905 cursor split on public e79, composed at 7a19ccbd. The state and eight operations move unchanged into Compaction/Cursor; the existing module retains all laws and the checked finishing loop, with explicit imports for proof clients and the Vive umbrella. Register one source path for186 sources/63 unchanged fixtures. Preserve all185 prior inventory objects, all S-OWNER004 text, helper profile/evidence metadata and D22/C21. Existing26 API declarations, four C units and16 reference outcomes per arm retain their original8c8a/6233 qualification scope. No new compiler build, Audit, broad suite or timing.

Interface review at `bed41a498b4e28f0fb16295306db35940dd38336`: Reviewed the one-file df7 named-slot resolver change on public32ee, composed at bed41a49. The selected-slot continuation preserves first-match indices, types, floating precision and unknown-name/type diagnostics; numeric-index transfers retain their existing slotAt path. Read the three equivalence statements and recorded Lean output; full qualification accepted in14440 retains its original373b/df7 source and compiler-timing scope. Same D22/C21, all186 source-row objects and63 fixtures unchanged, with all S-OWNER004 text/profile/evidence data preserved. No new compiler build, Audit, native, broad suite or timing run.

Interface review at `0bb230f5de71559f6539c6977e6b7a4137ca9a71`: Reviewed the exact six7add scalar postimages and maintained refusal-edge fixture on public3865, committed as0bb230f5. D23/C22 records admission across shared field/word reads and borrowed comparisons under the complete checked both-exit forwarding closure. Slot-history preservation and local comparison initialization/restoration remain separate from full key-lowering, native rendering and provider correctness. Original joined0fe qualification retains its own source; ordered-library changes are excluded. Preserved all186 prior source-row objects and63 fixtures; four inspected paths and two admission rows extend the totals to190/65. S-OWNER004, cursor/Check content and profile/evidence metadata remain intact; bounded composed-source execution is recorded separately.

Interface review at `9856058ebc36d1fa5ef9694052aebae891a1a1f8`: Reviewed the one-file a51e B-tree range runner on public ae60, composed at9856058e. Batching retains the complete allocation-denial domain, geometry/shape and retry cases, and expected-result equations. Shared process rows reset allocation attempts/events and require zero live allocations before reuse. Original a905 compiler,32ee source and a51e runner qualification remain separately attributed; this composition adds no runtime or timing claim. Preserve D23/C22, all190 source-row objects and65fixtures, all authored S-OWNER004/scalar/cursor/Check text, and all profile/evidence metadata. Only the existing range_check.py postimage and reviewed-source pins change; no new compiler build, proof, Audit, native, broad suite or timing execution.

Interface review at `5408bbe7332372f7794ffa0bd8f4d7100d5866f7`: Reviewed the borrowed ordered-map/set additions in existing rows 132, 133 and 182 at 5408bbe7. Shared extrema, length/empty and set-relation queries use existing read-only loans and ordinary refusal paths; no new Surface syntax, connector or VC contract. Original 2b88 functional/timing qualification remains separately attributed, including the unsanitized map-owner scope. Preserve D23/C22, all 190 source-row objects and their order, 65 fixtures, and every S-OWNER-005 status, evidence and profile field. This checkpoint refreshes the review pin and generated appendices only; no compiler, proof, native, broad suite or timing rerun.

Interface review at `907f86fc31419987f1704a661ccfbb053027a45a`: Reviewed all 15 a640/d2fa source postimages on current public 6d, composed at 907f86fc. Low-word local representation and guarded read-only counted loops are internal backend selections; source words, aliasable read-only views, scalar failed-prefix behavior and Surface support remain unchanged. Per-step representation, selected-load and iteration-schedule theorems remain separate from whole-procedure native and toolchain correctness. Preserve D23/C22, all 190 prior source-row objects and 65 fixtures, S-OWNER-005 and ordered-library metadata; append only the nine named modules and focused fixture/doc files for 199 sources. Original a640/d2fa qualification retains its own source and product scope. This companion adds no compiler, proof, native, broad-suite or timing run.

Interface review at `7b019a3e017e8723083cee1fbb08d8cb3eddb3e6`: Reviewed the exact three 5a791dfe checker-split postimages composed at 7b019a3e on public 248c8e5a. Check.Resolve exposes declaration, call-argument and instruction resolution helpers; complete withChecked custody, scalar-call, finite-instantiation, disposal and table admission remains separate. ByteCalls imports the resolver without the full checker. Ordinary source outcomes, Surface contracts and host ABI remain unchanged. Preserve D23/C22, all 199 previous source-row objects/order, all 65 fixture records and incoming Surface/strip/ordered/S-OWNER metadata; append only core/Vive/Values/Check/Resolve.lean for 200 sources. Prior source/API and qualification evidence remains separately scoped; this companion runs metadata refresh, generation and checks only.

Interface review at `9c68a48e0eb02af838feba22b63a3938e200b21a`: Reviewed the 23 exact 09d940c source/doc/result postimages composed at 9c68a48e on public 114fa6d7. Consuming B-tree map/set iterators reuse original storage, transfer original entries from either end and require named ordinary disposal or transfer of entries with their settlement duties. Empty-only release depends on remaining iterator entries, not settlement of transferred values. Stack/rank lemmas retain degree-five occupancy, capacity and unique-resident-slot premises; no source/native refinement or new Surface connector is claimed. Preserve D23/C22, all 200 prior source-row objects/order, all 65 fixture records and incoming Surface/strip/checker/ordered state; retain the four existing library/client source paths in place with their new postimages and append only the 15 named iterator source/doc paths for 215 sources, excluding the three timing TSVs. Original native/timing qualification remains separately scoped. This companion runs metadata refresh, generation and checks only.

Interface review at `c56c72a921101079db6c1da5c8daeb65ddab2f1c`: Reviewed the 15 OR source postimages in c56c72a9, preserving the qualified ee7857 Core tree and incoming public 872ea0c9 Surface state. System and typed storage add full-u64 bitwise OR; the parser arm remains in Check/Resolve, not the full ownership checker. D24/C23 records this additive VC-001 source admission; existing valid Core semantics, Surface syntax/lowering and host ABI contracts stay unchanged. WordNarrow requires both operands below 2^32, while private low-word OR selection depends on upper-bit-insensitive uses and leaves formals full width. Preserve all 215 prior source-row objects/order, all 65 fixture records and incoming Surface/owner metadata; append only Constants.lean, value-syntax README and word_or.py for 218 sources. Original and focused compiler/native qualification retain their source scopes. This companion runs metadata refresh, generation and checks only.

Interface review at `7d38b275c97830ac31c45098d4916dced78fe826`: Reviewed all ten byte-range, LSB-first bit-reader and reflected CRC32 source/doc/check postimages in 7d38b275, preserving distinct byte-range and LSB/CRC donor ancestry on public da3702e5. Include the published four-path B-tree child-split median routing change: duplicate refusal and left/right descent retain their contracts. byte_move validates both complete ranges before writing and supports overlap; byte_fill validates its value and slice; bounded LSB reads preserve cursor/output on refusal and CRC32 accepts incremental reflected state. These are ordinary library procedures using existing Core operations, including already-published OR; they add no language admission rule or Surface syntax/lowering. Preserve D24/C23, all 218 prior source-row objects/order, all 65 fixture records and incoming Surface/owner/OR metadata; append only the ten named incoming paths for 228 sources. Historical source-specific qualification stays separate, including the reported byte-move overlap regression of 68-73x; no new performance or compiler-refinement claim. This companion runs metadata refresh, generation and checks only.

Interface review at `5a8f4540742ced8549b15369ad6bbe88ee6f5fb7`: Reviewed exact frozen 5a8f4540 over public384e67bd: all six record1ba8 and eight final projected-keyd406 source postimages match their reviewed donors; every other public path is preserved. Retain the published directional byte-scan and Reference/Operations split, plus Shahzad c9fa S-INFER-002 and all incoming Surface metadata. The scalar certificate covers only inputs outside the complete pack/unpack footprint. B-tree K:ord admission preserves payload duties; try_insert returns duplicate inputs and occupied entry still requires a disposer. Directional guards retain scalar propagation/partial-refusal fallback and local memory proof limits. Advance D25/C24 for additive Core admission; no new Surface syntax, lowering or ABI. Preserve all228 prior source-row objects/order and65 fixture records/64 fixture sources; append only12 named paths for240. Source-specific owner qualification remains separate from this metadata-only refresh/write/check; e013 returned-loan and af48 model changes are excluded.

Interface review at `6a8907ce722e111e021beb52926bf29f26b9111e`: Reviewed the exact 14 e013 returned-loan postimages on public D25, composed at 6a8907ce. D26/C25 specifies multiple shared reference/slice origins, universal forwarding coverage and local read-loan joins; declaration query loanFromAny retains single-origin loanFrom, exact scoped-view and single-receiver owning-host limits. Preserve all 240 prior source-row objects/order, all 65 fixture records and 64 source bodies, S-INFER-002 and incoming Surface state; append only seven borrow-origins paths for 247. Local loan-state proofs retain slot-table and native/provider limits; the committed native ordered client observes status/value, while separate owner pointer-origin qualification retains its own scope. Exclude separate cursor algebra and model work. This companion runs metadata refresh, generation and checks only.

Interface review at `a2ceedc336ef5568cceb0e3474bc7e394042ac3b`: Reviewed the exact 58-path c1da Core union on released Surface 4ff, composed at 3db1b3, plus the scoped paired-order fixture a2ceedc3. D28/C27 specifies exact ordered paired views, distinct alternative-origin loans, paired declaration metadata, retained by-value foreign-word forwarding and ordinary signed i64_to_f64. Preserve all incoming D27 three-cause and query-refresh source/evidence/checkpoint fields, all 247 prior inventory rows and 65 fixture records; append 14 reviewed paths and four admission cases. Existing selected source bodies advance deliberately, including the retained foreign-word fixture. The original c1da executable passes the four new admissions; model, pointer, native, Surface replay and publication gates retain their separately recorded scope.

Interface review at `714823395e1f1a3115f8ea6912a313cbcb11bdd4`: Reviewed procedure scope, primitive slot use, host overlap guards, the repeated-store selector and its field and counter proofs. The recovering B-tree entry returns the candidate on a hit and transfers it to the vacant ticket on a miss. Reviewed editable heap roots and the intervening checker and native changes under the existing Core and Surface contracts.

Interface review at `2e107e4b4c27f9825fdb7730ab2a3fd7b3dda9a5`: Reviewed explicit live word inputs, their private copies and both ordinary exits, checked declaration names, generic specialization and scalar call admission. The intervening reference API, indexed-fill proofs and guarded C rendering keep their separate execution and trust boundaries.

Interface review at `4ad9f71d5679c7337f00151131ea07d4f7dffe68`: Reviewed the added compaction cursor sources of slice.open, their result origins, the Reference projection, native bounds, and checked IntoIter and Drain wrappers against the existing compaction and borrow rules. The component proof, pointer observations and complete lifecycle clocks retain their separate scopes.

Interface review at `501b1499b64e492a4ed3e2cf466667f8bdff1f6e`: Reviewed exact six-byte scalar storage in both byte orders, checked refusal, the U48Order library family, and the reference field-slice proof. Surface byte-map lowering remains pending.

Interface review at `e077e69809b063122cb1594d9fe5fbb00f4b9859`: Reviewed the owned and shared compact.len operands, the checked unread count and native bounds, and the consuming iterator and drain on the joined six-byte-field source.

Interface review at `aa6021b9c99acabad89a5cb732ed0d0f6b22077e`: Reviewed the direct slice checker, windows, host export exclusions and local C packaging on the published address-width and modular-fill compiler. The incoming Surface private-instance projection preserves borrowed-position exclusions.

Interface review at `9d34bbe4d2cc7e374c549c639e34e00d26806089`: Reviewed checked buffer contraction, resident-loan exclusion, the two ordinary exits, native and owning-host allocator behavior, and the vector adapter. Earlier rules retain their separately recorded evidence.

Interface review at `b728584090b75bf14b57a75e95706a3f4c767c56`: Reviewed typed storage worker admission, disjoint captures, generic mobility and transfer ABI, protected pthread dispatch, and the ordinary channel and heterogeneous session library on the public declaration and call-access refactors.

Interface review at `663bb0b055c181f122bf744cd512274d8dd772a4`: Reviewed the call checker and checked host bounds for a literal empty mutable window beside a whole parent, and checked scalar buffer copies from resolution through Reference and native execution.

Interface review at `64c40a5e17967067126bb8143ea616497975cce9`: Reviewed immutable byte anchors, root identity on entry and both exits, and argument preparation for projected calls.

Interface review at `89464ae04ca5c50395a86033fc316650af3b1c10`: Reviewed Core changes since71d5f752: shared Range.preservesSlot certificates and edge proof, record-field entrySlots prefix repair, and typed call/byte-window resolution extracted unchanged into Check.Arguments. Added its source path. S-OWNER-011 lowers existing private calls; no Core ownership, descriptor or host rule changes.

Interface review at `7a5833642d4b98be3cb0f2de74195bc0be79a333`: Reviewed the incoming StoredWord inclusive-bound transfer/join/widening and reachable-value certificate, WordDemand private-local mask and per-consumer checks, argument/entry preservation including initialized byte locals, CountedAccess fixed-table selection and native worker fallback. Added WordDemand and WordDemandBounds sources. Public Core grammar/ownership/descriptor/host rules are unchanged; fresh462e9907 Surface receivers preserve all observations. Native C and physical adapters retain their separate trust boundary.

D60 conformance correction: Rust Values export already admits immutable byte literal locals after D59. VC-013 and the profile summary now state that exception. The floating-local and local-position rejection fixtures require the current full diagnostic; both remain negative fixtures. Surface host admission is unchanged.

Interface review at `3faf84c28a2449b99ab4c7b87533b4c60abb44b5`: Reviewed scalar-only calls in CountedAccess preserving actual-slot writes and failure prefixes; extracted ByteRanges.separateArgs and C signatures retain definitions and host imports. Reviewed PreparedTables source-local lazy cache, duplicate-origin fallback, name-independent failure eligibility, unchanged per-root foreign admission and single-export fallback. Added CSignatures inventory; no Surface grammar/custody/host admission change.

Interface review at `7a90987238c92fe0d714c2070837fa61582914bf`: Reviewed named borrowed-byte fields and their query metadata, per-access failure and partial writes, and declaration exit statuses for invalid source, I/O and usage.

Interface review at `b9d273991e69f3c307e144d79efaef5382f2a937`: Reviewed the exclusive sparse move, its ordered original residents on overlap, refusal frame, and wrapped deque admission on public exact reserve.

Interface review at `9f94e81e9ab9fef176f068d5836530890629f6c1`: Reviewed the checked scalar append and both word-vector capacity paths on the current public compiler. The operation excludes affine or borrowed elements and preserves the original frame and allocator on refusal.

Interface review at `9ac1030644416e7f5cbe91850700712521eeb0e3`: Reviewed private synchronous C reads on the published buffer checker and the corrected scalar append and sparse storage sources. Byte inputs stay live on both exits. Native code passes the original pointer and length. Declaring-module grants and local concurrency checks limit where the call can run. Bounds, retention, mutation and unwinding remain provider obligations.

Interface review at `8022b5b9206725efc42aca2b357c276ed6cd6d88`: paired typed slice admission and ordered descriptor protection; single-root concat and two-root join.

Core's VC-016 table rows accept an explicit big-endian quoted entry. The decoded bytes fill the table's declared width and select an ordinary word value. Surface S0 uses its existing word-call interface. The implementation review is at `4fefaeb584858fc362319cafdb67853cfd803003`. [Core literal tables](../../core/spec/SPEC.md#vc-016)

Interface review at `2a0ff3db2a4bb6cc713eefed182a1c4cc6eff404`: Reviewed ordinary Core word-result lowering, the existing scalar checker and reference/native call edges. Surface scalar lowering keeps the existing call ABI.

Interface review at `90006b868734b5cebb9375f1af46140106c2e8d9`: Reviewed VC-005 exclusive mutable byte positions at entry and on both ordinary exits, exact descriptor transfer, and the checked record swap and rejected mutating call. Surface lowering for mutable positions remains pending.

Interface review at `ee7dadf2a9550129087f54a46ef66155d1bd12aa`: Reviewed foreign byte-view admission, C parameter mutability, scalar publication and range checks with the current record-position rules and Surface checkpoint.

Interface review at `ad38ea5329326a1c1d3ad6d9239eae7e026cb2f6`: Reviewed disjoint scalar copy and mutable-child swap in the checker, reference machine, native lowering and library. The executable fixtures exercise refusal without writes and a sibling refusal after an earlier committed swap.

Interface review at `36fcf7a4b4f21ea0eb89d5e94bda7c2223911d9f`: Reviewed disjoint scalar copy and checked mutable-child swap on the preserving source, including the raw C0 types, procedure exits and host-view declarations in IR/Declarations. The paired reference keeps the newer model and Surface provider boundaries.

Interface review at `13806a835d5f8f9cd1884ef40d858ae6d36241e4`: Reviewed checked scalar field snapshots on public contract 64, including record/layout precedence, the two source-located refusals and the retained-owner receiver.

Interface review at `b4e1498bf68b078f86b6c7c0fdf539b2a0c5f4d6`: Reviewed exclusive child lowering, checked interval bounds, owner-preserving permutation proofs, native execution and the field-expression contract retained from 38ae.

Interface review at `9da3b95117291c8ffb73cc11ca5e2218d8f47dbb`: Reviewed VC-007 finite inline layout, finite generic specialization, recursive child transfer and closed structural disposal.

Interface review at `d9cffebdd188b865b1db621ca1100e8023288f41`: Reviewed the finite ownership graph, bounded-stack native disposal, original host addresses and the checked iterative program on the corrected source.

Interface review at `0473353f693749db00d5016f54981a09fd0615f9`: Reviewed concrete method selection, the retained-formal proof, nominal ownership of bindings, private declarations, returned loans, worker effects and the generic slice consumer.

Interface review at `2f342e31daba3517105e5716a06c772a11ed2f4b`: Reviewed the private Ordering result, structural and word constructors, external module boundary and migration of the slice comparator on the issued Core compiler.

Interface review at `7f1edb362f24fc654aa6bbd1a6e4de3dcc3df68d`: Reviewed the scoped child read-view lowering, root-backed loan lifetime, callback boundary and unchanged Surface scalar profile on the joined compiler and library source.

Interface review at `0b390b71d89507b954f26fabd3c015162931a733`: Reviewed the literal relocation of eight key kinds, derived instances and both RefRelation cases into Keys.Kind. Core and Surface syntax, admission, custody and ABI are unchanged. Runtime validation and timing remain the original 16c0/0ecd observations.

Interface review at `035a6eb2de633a6a071b53da3ed9d535c45a66c0`: Reviewed child-relative split lowering and its bounds proof alongside the published key-kind definitions. The existing root-backed view and the typed Surface boundary are preserved.

Interface review at `49c518b3e164d6d39df6b1287327f590ad218f78`: Reviewed the literal move of procName, Emitter.place/arg and Instructions.label/go into Native.Operands and the three importer changes. Core and Surface syntax, admission, custody and ABI are unchanged. Runtime and timing remain original a2a/ca8 observations.


Interface review at `b69890b9c212fb784ec9e9aca221b25a079d8784`: Reviewed the two slice-sorting modules and their eighteen retained fixture, oracle, clock-preparation and coverage files at this merged revision. The library uses existing static methods, borrowed K:ord comparison and ordinary custody/outcome rules; Surface grammar, Core language admission and ABI remain unchanged. The original timing runs and a2a2968/4de3387 program checks retain their recorded revisions.

Interface review at `38c57d72e9e4afde9b865bd674c8b888090641ab`: Reviewed typed resident-call placement and the scoped slice APIs on the public Surface integration at cf3098579. The source records the resolved handler and argument roles through generic specialization. Bounds, both ordinary exits and the separate fault path have the same language semantics. The Surface failure-scope and conversion evidence keep their original source.

Interface review at `b5413455ade604132125d76b737c4f16a7c77bea`: Reviewed resident callback placement on public 5dcdcdfe. The checker resolves a private handler in its defining module after all generated workers enter the final scope. The generated call and its typed metadata select the same handler even when another module defines a private procedure with the same spelling. Both ordinary exits preserve the resident and its checked state. The companion Surface grammar and supported lowering are unchanged.

Interface review at `ed3895abf1195c780b08ed4d3b5387dfb9c735dd`: Reviewed the final e7d54c45 resident callback, the dynamic same-spelling regression and the external owning Rust client on public 5dcdcdfe. The checked worker resolves the ordinary handler in its final defining-module scope. Child bounds, both ordinary exits, live owner settlement and fault unwinding retain their existing semantics. Surface grammar and lowering remain unchanged.

Interface review at `198e36c6ae86d6083e4bd65b2d3548c3024758e7`: Review the joined resident edit, bound mutable-child targets and occupied sparse rotation on the published owner-header and word-update compiler.


Interface review at `c9b09ee00c275b90c4168db21409efa1f9c732eb`: Review positive literal divisor successors, Rust refusal labels and the bounded forward word-map renderer against the unchanged Surface interface.

Interface review at `8c23a4997415b62211aed0913bbb2ad9fd9a47e2`: Reviewed the checked sibling origins, whole-owner and same-child exclusions, specialization and exterior-cell proof at the recorded source. VC-007 now admits a read of one split child across bounded work on the other. The two formerly refused examples are positive. The companion Surface language uses its existing custody rules and has no new surface form or connector.

Interface review at `b975ca3210583eb4bd374e3d5321185e549ca709`: Review the integrated library's mutable deque, slice, splice and policy methods with checked sibling reads, the reachable nonzero literal division successor and the native modular map renderer. The reviewed Core operations implement these library APIs on the existing custody and Surface interface.

Interface review at `b13473051925ad5d81d90db2159247f0a9ddfebd`: Review checked two-range loans with the integrated sibling and arithmetic compiler, the indexed-row API, and the transfer of a typed row vector backing.

Interface review at `1cff383bc8b7d8cc19916f2abd042bc24ffc1bc3`: Review read-only scalar forwarding through joined dispatch on the typed-range source. The primitive preserves every caller slot on admission and launch refusal; worker calls determine their own writes. VC-007 scalar certification and VC-008 worker mobility use their existing rules.
Interface review at `02c9bbff099218465eba33e4a18f10c866c3615a`: Review the owning byte vector and UTF-8 transfer, bounds, active view exclusion, and packed validation proof under the existing private-record and ordinary-refusal rules.

Interface review at `1b637e2f63f6e59be1c5e43d26fc6157d3259330`: Review scalar construction, fallible string capacity and the checked packed copy used for typed scalar and borrowed text append.

Interface review at `60c75510fa5b59c96da9db4201f73821d02bd9f0`: Review the owned UTF-8 vector and checked scalar or substring append on the preserved joined-worker compiler and both ordinary worker outcomes.

Interface review at `afdf101e059afcedc7ff604d3640c41683e862cd`: Review the initialized word prefix, fallible capacity growth, and typed aligned or shifted copies of owned byte ranges.

Interface review at `3f3cbb85da313c48d7b0f742b6201354c1f98afd`: Review the shared word-slice comparison, its unchanged loans and allocator frame, typed UTF-8 split and literal matching, and checked negative and native fixtures.

Interface review at `1046e9e7845b4bb8222ce5a81076ceee05cf9578`: Review nativeC public literal and computed table listings, existing private-table visibility, unsigned widths and whole-output initializer refusal. Surface scalar-0 lowering and existing ABI remain compatible.

Interface review at `2666e185ff73583bdf90098a5c7dfcc8c2cc2b3c`: Reviewed direct closed-callee custody, fault versus ordinary or preflight refusal, joined incoming byte reborrows, bounded stored minima, final-record observations and the preserved parser/operand interfaces. Surface retains its existing source grammar and connector scope.

Interface review at `00080fe0656f652f347be2c4a211a4fa802b4aa7`: Review nested typed packed-word byte windows, complete-word origin and byte bounds, scalar mask and reverse search, literal substring methods and their checked fixtures.

Interface review at `cddd12e5153a226f1e844c3586784954c73dcfbc`: Reviewed quoted u8 table expansion, width and entry limits, and native FFmpeg format selection against both upstream releases.

Interface review at `ca6bcb3332a262cea9065c899b49c2e40b8e6338`: Reviewed the merged checked storage and quoted-u8 table parser. The Core and Surface records retain joined incoming byte loans, closed-call refusal, word-slice equality, record lowering, public table listings and quoted byte expansion. Existing independent compiler and adapter qualifications remain at their source revisions.

Interface review at `1d6f8ec380f377d62ae7027fb1f7ef8f805ec242`: Reviewed logical byte windows anchored to initialized word slices, their narrow and nested bounds, literal string search and owning splits together with the existing quoted u8 table, closed-call and joined-byte rules. The original compiler, library and native evidence remain pinned at their respective sources.

Interface review at `edb56259b1359e4718ef54014b678c5aa67f927f`: The native export diagnostic at 16505b5 names the input file and explains the storage import and flag alternatives. Instantiation at 9e184e5 imports only the program IR. The reviewed source preserves the typed export admission, published word and byte interfaces, and library behavior. The 491 reviewed files and the Surface scalar profile still apply.

Interface review at `9ec87d7dd8e99e93768309dd0179b0dc7e55f71e`: The proof of window_equal_lane now derives byte independence from carry-free word addition. Lean 4.19 checks the original statement with propext, Classical.choice and Quot.sound. The byte mask, source program, runner, and Surface lowering are unchanged.

Interface review at `b59974c6392592d3868943af4e39ca088f76ae72`: Review adjacent byte searches, overlapping immutable word spans, matched instruction counts and kernel-checked library proofs.

Interface review at `de6ce486fac7b5d4e381658841be66b3995733eb`: Review borrowed forward and reverse literal matches, ordered cursor loans, haystack-only results and the four Rust iterator entries.

Interface review at `e1e4539a9d41f0eee3c0e2a328601c177f545ba6`: Review four borrowed match iterators and their ownership fixtures on the authenticated c6afea87 pair-search source.

Interface review at `223a8bbe594a22df42f7c6bd83dcdfceb3baf008`: VC-005 and VC-008 agree on joined borrows of incoming read-only word spans and compatible byte views. The worker rule, nested backing proof, 499-path library register and 180 fixtures retain their source qualifications. The Surface scalar profile keeps the same interface.

Interface review at `e98478b699b1514e399963b67f9c411de7d44f24`: Reviewed the separate Check.Declarations module and unchanged instruction resolver on current joined word spans and literal match iterators. Declaration and slot checks keep their bodies and public names; Surface contracts and all 180 fixtures remain compatible. Original 503/8b0a qualification is retained.

Interface review at `c9fb9722e8169464269868aa55b605b10098267b`: The borrowed Rust backend groups checked immutable byte scans and preserves short reads and distinct mismatch exits. The public integration reserves plain equality searches and keeps the current library, application sources, Core and Surface contracts. The two original studies retain their measured issuers and adverse short-input rows.

Interface review at `82dfc33202fe54e93eea9f3974e4189d3e99a98a`: The borrowed byte scanner keeps an existing first-equality search on its source path when a miss advances, including when a hit tests the byte again. The opposite equality edge remains eligible. The published word-span review, 501 source records, 180 fixtures and original timing issuers carry through.

Interface review at `1d68298dc94935fe03d89de6dacb3adde2bc3190`: Reviewed the unchanged exclusive-slice line matcher and operand declarations in a separate module on current checked Rust byte scans. Worker construction, source order and generated program behavior retain original 840/6bf qualification. All 501 predecessor source rows, 20 contracts and 180 fixtures remain compatible; the new line module makes 502 sources. Surface behavior is unchanged.

Interface review at `93c20acf51ac139f4174f48d9741b564d8279810`: VC-005 and VC-008 cover joined shared references and slices of word, f32 and f64. The normal Vector example borrows a slice and one of its cells. The checker proof excludes reserving a retained buffer, replacing an element, or copying into the buffer from a read-only slice. The Surface connector and raw host interface keep their existing scope.

Interface review at `d6ecebdbc477372247f53c6bb70cbf62faeb5497`: Reviewed the typed ambient binary32 library and private word-ABI runtime leaves, including signed conversion and unit-scale bounds, sticky flags and host-controlled traps. Core arithmetic admission and exported host types are unchanged. Surface scalar lowering remains unchanged; all 503 predecessor sources, existing contract fields and 180 fixtures remain compatible. The runtime header and library append two reviewed entries.

Interface review at `3b3d87e4199e8e8f022f1cb5cc186303d55ff2db`: Add checked borrowed literal splits, their bounded remainder and exact haystack-only results. Retain the existing pattern, input, storage and Surface provider boundaries.

Interface review at `78aaf6bc5906269daeb9a4aded1d2e7b959d4228`: Review the seven borrowed split iterators, exact remaining slices, the Rust 1.88 corpus and segment costs on the published 8406416a match-iterator source.

Interface review at `6efd9ef6e846d5383c60a1569cf987d69cdcf69f`: Integrate the seven checked borrowed literal split iterators on public d198 while preserving the VC-005 and VC-008 incoming word-span and byte-view rules, all existing fixtures and the new Rust receiver.

Interface review at `457a9bf0dd0327a9c06229b1f9d1c1bd2ba1238f`: Review seven borrowed split iterators on the published declaration phase, preserving its 500 sources, the word-span rules, earlier fixtures and all independent review documents.

Interface review at `d8009a0a90c2dab926a754fd26eb6d442472f312`: Preserve the public checked byte-scan planner and all seven checked literal split entries.

Interface review at `942f91fd0584dc645354d8a25c9cd680e0d032eb`: Preserve both published compiler entries and all seven checked split methods in the paired register.

Interface review at `8c999a5e77c6a1d126e6155bc04aa2d67769d667`: Preserve public scalar sharing, the Vector fixture, byte-scan planner, line matcher and seven checked split entries.

Interface review at `1da326074477f6ef9740ba5e04acd2c948ff4582`: Reviewed the seven literal UTF-8 split iterators, exact two-input loans, haystack-only remainders and three exercised conformance fixtures on current scalar-view and ambient-f32 source. Preserve every one of the 505 predecessor source rows, all 20 contract objects, existing 180 fixtures and both compiler/native trust boundaries. The seven source entries and three fixtures give 512 sources and 183 fixtures; Surface provider lowering remains pending. Original normal6f7 execution and instruction records retain their issuer.

Interface review at `60afcc69e83c9885f64617d9da52322a0b643c38`: Review the exact native call-operand extraction on current main. Ordinary and joined argument spelling retain source order, fixed-window guards and scalar restrict temporaries. This is an internal renderer refactor; both language interfaces, all 20 contract objects and all 183 fixtures remain literal, including scalar inputs, borrowed text and ambient floating operations.

Interface review at `c401bea0c111f1619caf56f5b4fc2d315f061627`: VC-005 and VC-008 cover the inferred scalar-element requirement through ordinary and recursive Core calls. Closed elements are word, f32 and f64. The checker keeps custody transfer independent. The tested generic Vector reader and the fixed-point proof retain their original issuer and the Surface connector retains its existing scope.

Interface review at `a044141e27c6591a79a7ae0ff59e070e9c672bcc`: Review the exact inferred scalar-element requirements for generic joined readers and the represented-call fixed-point theorem, retaining its explicit binding/final-demand hypotheses. Only required element bindings are constrained to word/f32/f64; mobility and scalar borrowing remain separate. Preserve all 513 predecessor sources, 183 fixtures, text splits, native call operands and ambient floating-library boundaries. VC-005/008 add only Core status text; the Surface provider remains pending. Owner post-quarantine compiler and 768 scalar/48 Ticket histories retain their original issuers.

Interface review at `0d0e76f897ebfd3aa420340aab78e0df49579da6`: Register the ASCII scalar and adjacent packed-word proofs for short literal split and match iterators.

Interface review at `91314057492829e793e6d24b388aebe4b56b3728`: Preserve all 512 published sources and all 183 fixtures; add the short literal scalar and word-window proof.

Interface review at `d18eba8db8d3bd4ebbc8c3600b91824d820b7f77`: Review cached literal traversal, checked ASCII boundaries and the adjacent packed-word lemmas. Preserve all 515 prior source rows, 183 fixtures and all 20 contract objects, including inferred generic scalar requirements, incoming loans and ambient floating operations. Add only ShortPattern.lean; Rust text coverage remains 51/117. Original bb4a/6f7 histories and a445/0d0e 93 marked operation/scalar-result frames retain their issuers; construction, complete-byte verification and destruction remain outside the instruction marker. No Surface provider or compiler/runtime/host ABI change.

Interface review at `3f4c2f62f0758ecffe95f832f6a868492ccea986`: Review the unchanged-language native identity-map prefix for opposite-endian 16/32/64-bit words. Preserve the actual final scalar word, cursors, continuation, disjoint-range admission and fallback. The mirrored-lane theorem concerns the modeled bytes; native C/compiler remain trusted. All 516 prior sources, 183 fixtures and 20 contract objects remain literal. Register four existing changed matcher/proof/control sources. Original d171 and separately registered public PCM cohorts retain their own instruction counts and ABI; the initial incompatible caller and later cache-incident trial are not qualifications. Surface, host ABI, runtime and port source remain unchanged.

Interface review at `b8d5f5ddda7eaf8cdee28b7c1027b3c813cfd755`: Review the exact Rust result-retention/ordinary scalar-forwarding module split. Preserve the established ScalarInputs.Preservation import and retainsFormal_slot theorem, default specialization guard, existing lookup order and runtime policy. Register three changed source modules after all 520 predecessor rows; all 20 contract objects and 183 fixtures remain literal. Both Surface/Core language interfaces and host ABI are unchanged. Original b2d6/9dac edit-to-Clang observations, ordinary525/527 facets, Rust cases and compiler instruction/image tradeoffs retain their issuers; no result from the failed two-site historical reversal is claimed.

- 2026-10-30: Review captured modular word-map bounds before native counted loops. Keep the real mapper before each store, wide-capture fallback, empty result, and original signed/endian paths. The guarded-word lemma covers its modeled operations; no new language admission, host ABI or Surface connector. Original restored-control/7ac PCM observations remain separate from this preserving public composition.

Interface review at `fe361843c24e49f1be0ec68382dcb1259055db25`: Review captured modular word bounds before counted native loops; preserve exact fallback/call order and original-study attribution, with unchanged Surface and host ABI.

Interface review at `af48b7b15c560f1d05925131fbbed84ffa89bae6`: The joined reader proof follows a direct scalar demand through any finite path of recorded ordinary generic calls and classifies the concrete caller element. It retains the existing Core and Surface rules and has no runtime or ABI change.

Interface review at `d7b0b3545a6e8bf0d5d6afc4327c8aef9b09052a`: Review proof-only scalar demand paths at a successful fixed point, preserving declared represented-path hypotheses and separate fuel/elaboration/native limits; no executable or Surface admission change.

Interface review at `fb6fc864d72a3e762b003f9893b1bf7cf29c4f2f`: Review four Rust ASCII whitespace methods, mixed cursor directions, exact original string ownership and the lane proof.

Interface review at `f3b1fa3fc3f37e79067e19f8033fe8eb27791802`: Review opt-in C11 checked-word result transport, generated-header regeneration and preserved view/exit rules; Surface scalar and Result pointer conventions remain unchanged.

Interface review at `a8c404ae46c116f86facdfef6f1d09a213e5d60d`: Joined inference accepts precisely when the recorded calls have a satisfying assignment of mobility and sharing requirements. Lean proves that the returned requirements are least and the actual iteration bound suffices. Core and Surface interfaces stay the same.

Interface review at `8bf7acd7b3bc88f549f2ae08e4c827761fdbc412`: Review the measured shared ordered iterators while retaining the published bounded inference proof, C value interface and existing paired fixtures.

Interface review at `a9e2979b997ab55418113f52a8720765966dc0a4`: Review checked original-byte storage and bounded octet search while retaining the published ordered iterator, host value and principal joined-reader records.

Interface review at `98768269f20826be93140a4f859a365e8ddcdffd`: Verify that the enabled disposal checker admits an implicit disposer for recorded direct drops and retained caller unwind slots. The verification module shares the actual site and inference definitions while preserving the language, native entry and host contracts.

Interface review at `d57fdeef2b1df77f3c2300e48aa556ff4d16ea4c`: Review the unchanged slot-write definitions and proofs in their IR-only module. Core admission, ownership, native interfaces and Surface contracts remain unchanged; the measured e9d1/3776 edit-loop results keep their original scope.

Interface review at `a9ab16a2b09e6fb0551cb97c5f45bd7f64fff714`: Verify octet loads and searches under scalar narrowing and cover every finite reference value in the release inventory after introducing u8. The two proof modules restore the aggregate verification target on the octet source.

Interface review at `852b71c4ad6705c3c98b02cf20666170f4831596`: Review the EOF-anchored bounded MSB field reader and the generic cached-word Rice prefix scan. Field-width and position refusals, ownership and native/Surface ABI contracts are unchanged. Preserve the original Clang 18 normal-build, cross-target frame and registered-codec timing scopes.

Interface review at `bff307525c9b20a4c7b091b840258ee69e7e0788`: Review the shared heap and line APIs, original byte and owner evidence, and measured traversal reports while retaining the published ordered and checked scalar records.

Interface review at `7727d2dd65f40c28479b36914f092218d06445ec`: Review the shared line and heap iterator sources and fixtures with the published octet proof and CID records.

Interface review at `cceffbcb2f3007041e852f33fbb501764c1a7aac`: Review cloned double-ended line cursors and heap iterators that retain their original owners. LF/CRLF clipping, exact remaining lengths, retained residents and owner-origin refusals use the existing storage contract. Preserve the original 58d98/600bb runtime and marked-cost evidence; Core native interfaces and the pending Surface connectors remain unchanged.

Interface review at `4c001d097b566ca933eb919a1d0440d91e5642a9`: Review exhaustive octet declaration-type projections and the scalar/nested-slice regression. This restores u8 metadata already defined by Core while preserving Surface word-only admission, host transport, all contracts and fixtures.

Interface review at `f2afbac826b82304c5de78ad7e7293d812d802c0`: Document opt-in Rust bindings for typed C value results, call-scoped slice inputs and the unsafe boundary for reachable foreign providers. Existing pointer exports and Surface lowering retain their interfaces.

Interface review at `2eb1fb19f76f2a6e87c1f2b6c3b090a652d640b6`: Review generated Rust bindings for checked C value results: call-scoped byte/word slices, fresh word outputs, unsafe reachable-provider calls and required module grants. Preserve octet declaration projections, shared line/heap traversal, existing pointer exports and Surface scalar lowering.

Interface review at `8f579a5bfa87684662c201562ae4bb2b1ae81c71`: Prove that selected drop and fault-unwind slots have no finite owned path to a declared resource. Check actual type substitution on recursive and phantom resource arguments.

Interface review at `3f39c43b55a4be2f6a0e37c6f6000c3c3badd0e2`: Define the compiled and interpreted provider snapshot and source-only modes. Use one Core loader pass for the returned texts and checked public interface.

Interface review at `5ff05323ecc02d2b2d42a734b806dca6381a90a6`: Review shared checked-source and name-independent literal-table preparation for Rust export-many; preserve root diagnostics, output order and write-after-all-roots behavior. No language, ownership or ABI admission change.

Interface review at `6c9fedd890a4bd4d760cf23f06c0409a90db02d9`: Review the shared Lake DeclarationAPI dependency for compiled and interpreted declaration queries; one module job graph, unchanged query behavior and nativeC configuration. No language, ownership or ABI admission change.

Interface review at `06bbbe12a45612af14ef9ee16517a8dbfbc38386`: Review Unicode whitespace splitting, both-ended trimming, original owner bounds, scalar and range comparisons, and measured text coverage.

Interface review at `4f7f835dbf4a0ae35bd6e93123349206a6769d3b`: Review Unicode whitespace splitting and trim ranges on the published line and heap sources, including all scalar and original range comparisons.

Interface review at `bc696ba9d69b2db92b7a757bf9f5e407fcfd7e15`: Review the buffered delimiter scan, the closed original-byte range and actual paired performance while keeping every published API and fixture.

Interface review at `6c65765d717ed9c8aa23f551963a2cf174eb9edc`: Review the checked buffered delimiter mask and measured split traversal while retaining the full public line, heap and Surface records.

Interface review at `a5015d37abcf50b755526dd22ab87adae4e128f8`: Review the combined checked Unicode and buffered delimiter paths with all public source and fixture records.

Interface review at `e087d87e5a8432b0b8378ab936a630609ea32ee6`: Review buffered splits and Unicode text on public VC-013 revision 75 and preserve the two Rust source records.

Interface review at `432f8d66253c0f78bccd2f12bb33dea51efdf596`: Review buffered splits and Unicode traversal with the published resource-path proofs and Rust-binding interface.

Interface review at `c06dab8d7e936c5d078ffc2809f238d3ae334471`: Review original list clear and reuse, shared list and hash emptiness, and mandatory disposal refusal.

Interface review at `a019ff0c5f6b31972bff684673b830bf8b37ea68`: Review list clearing and shared emptiness with the published line, heap and Surface records.

Interface review at `0f5384d2cd80a4e7c57c6c27b0e2d9610ac61e5e`: Review ordered list disposal and shared collection emptiness on public VC-013 revision 75.

Interface review at `64e6d915e6cf5e9b91f5492f476d358fafca9e15`: Review list clearing and shared collection emptiness while preserving all public resource-path and Rust-binding records.

Interface review at `00fdfe2fa3abfdc2a8d3421d32b0959f948b4987`: Review the VC-005 identical immutable owner rule and ordered projections while retaining the Rust-binding interface.

Interface review at `8f6d23ce424ea68bbd0d31e53f00e0c46923c3a1`: Review the VC-005 identical immutable owner rule, ordered projections, split and trim traversal, list clearing and shared emptiness while retaining the public VC-012 and VC-013 interfaces.

Interface review at `54408fcf21d5a2da7fc6a7efb5124b5107301a77`: Review text iterators, collection clearing and positions on the same immutable owner while retaining the canonical provider editor, Surface evidence and native package graph.

Interface review at `1602e5f1175539bc658ec10801620d65de65e1b9`: Review the original R17 indexed-buffer operations, R18 parallel-site metadata and R19 narrow-shift imports together on f434 main; retain the three new source modules, existing admission and ABI behavior, all 20 contracts, revision 77 and the 212 fixture objects.

Interface review at `575a47b22ca935dcd3fe61fa55f94dc5f8bb9323`: Review the checked MSB prefix helper and its AV1 caller with shared OBU selection and FLAC stereo output. Strict reader cursor refusal and the Core admission/transport ABI are preserved; the new adapter export is port-local and Surface remains compatible. Retain all 641 source rows, 212 fixture objects and contract revision 77.

Interface review at `70e77192c5908ecabad4104f9b44b9437f1d183e`: Connect the production generic-call disposal fixed point to concrete specialization. Only actually owned parameters can introduce a resource into the instantiated argument.

Interface review at `3de03e3fc358f81571e2cdc8897330ffb8d64f7c`: Separate unchanged foreign output-slot effects and parameter shapes into declaration-only modules. Public names, custody/admission, renderer bodies and ABI remain unchanged; both C78 specifications and the Surface companion stay compatible.

Interface review at `1469b92c73c6bdd6b87e8b4c1de74320fc3a3ae8`: Review the checked signed-field library spelling using existing word shifts. Values, cursor/refusal paths and native ABI are preserved. Reference success fuel is one step higher at zero width and three lower for nonempty fields; C78 and the Surface companion remain compatible without a fixed library instruction-budget promise.

Interface review at `ec25cfa72c76d78bf5d9f5e8517e93a2b370c6c6`: Review the Rust-only separated-cursor selection, scalar fallbacks and exact cursor/count/endpoint exits, with kernel-proved mask and finite-word lemmas. Public admission, custody, ABI and C78 remain unchanged; Surface stays compatible and generated Rust/host refinement remains a separate trust boundary.

Interface review at `537ac0a984a8488d86e85f1d23cf4baa402b0dfe`: Connect actual source acceptance to the prepared disposal/parallel safety image and selected local resource exclusions, retaining explicit method/declaration/slot/type/scan premises. Register the nested-resource receiver. C78 and Surface admission remain compatible; CallHistory composition and native/foreign cleanup remain separate.

Interface review at `7a38cb800747ef7eee7c518cfcbae1cab583570c`: Derive collision-free issued method names, actual prepared lookup and substituted slot types for enumerated default-instance tuples. Preserve tuple order/duplicates and existing alias output behavior; register the erased-proof source and collision exercise. C78 and Surface admission remain compatible; enumeration closure and native/whole-history cleanup remain separate.

Interface review at `9922b8f38f6feeb17e6e26de432733b353f948d4`: Review discarded success-only scalar call outputs, ordinary type inference, source locations and their owning-result refusal.

Interface review at `c12e5418810fc42d61449f53aa5c6c5b9ccf813b`: Review source-rooted concrete method traversal and unchanged span projection dependency split on C79; retain Surface grammar/ABI and existing correctness fixtures.

Interface review at `b8007c987da9255ae2e01fb22a403becc9bc2899`: Review indexed-row extent preflight and checked two-trip lowering on current C79. Preserve admission, outcomes, custody, ABI and all 20 shared contracts and 215 fixtures; Surface syntax and its experimental byte scope remain compatible. Native selector/rendering refinement remains trusted.

Interface review at `450eaad2f44e2203c8f07fdffe076fe7fbbaffc7`: Review staged scalar destinations, private result bindings, ordinary return moves, and ownership on refusal.

Interface review at `1bd6b443693cd0ab046359536dd9150d3114469d`: Review the native input-plan map and constructor dependency split. The map type, emitted ABI, admission and C80 outcomes remain unchanged; Surface syntax stays compatible. Original build costs retain their 9be/587b issuers.

Interface review at `ec63d39eba0c135159eff6ab6e7a684b8f03206b`: Review scalar-call candidate selection before temporary slot lookup. Preserve candidate and first-diagnostic order, admission, ABI, custody and all C80 outcomes. The actual e54a/1084 nativeC receiver retains the original instruction-study pins; inherited vive is excluded. Surface syntax remains compatible.

Interface review at `82f895a38ab475b6a9a671707d017f1170a72bc2`: Reviewed Git 82f895a38ab475b6a9a671707d017f1170a72bc2: original owner-qualified bb399 typed-slice descriptor passing,2345 direct-callee split and3751 call-free B-tree repacking. Read all source diffs and both spec boundaries. Language syntax, public ABI and Surface profiles stay compatible; internal frame removal does not promise a new global allocation guarantee. Original f434/7c/3751 qualification and costs retain their actual pins.

Interface review at `82f895a38ab475b6a9a671707d017f1170a72bc2`: Reviewed Git 82f895a38ab475b6a9a671707d017f1170a72bc2: passing preserved slice descriptors by value (bb399/f434), separating direct callees (2345), and repacking B-tree indexes without recursion (3751). Read all source diffs and both spec boundaries; registered the new Callees module explicitly. Language syntax, public ABI and Surface profiles remain compatible. Removing internal call frames does not establish a global allocation guarantee. Qualification and costs retain their original source pins.

Interface review at `a80ece3da621c7c7984e8d4270f085c2c2929444`: Reviewed Git a80ece3da621c7c7984e8d4270f085c2c2929444: qualified GIF/TIFF LZW, GIF demux/mux/images and checked byte operations. Incoming Surface9087 export command, paired prose, checkpoints and fresh62f/82f conformance are preserved. Read all eight Core library diffs; registered byte_difference. New ordinary library functions preserve checked extents and separate read-only row envelopes from nonoverlapping writable grids. Grammar, public host ABI and bounded pure Surface exports remain compatible; providers/owners/operations/bytes stay excluded from the new Surface command. FFmpeg retains callbacks and frame/packet/AVIO ownership. Original costs and receiver pins are unchanged.

Interface review at `a53b11374b41b0e34ab168e37c662a2252cfeb85`: Reviewed ordinary calls with a shared continuation in System and typed storage, including success-only staged writeback and both incoming ownership states.

Interface review at `50d8b1fc2c74295713f9d5611985608be286f84e`: Review C81 ordinary-call joins and literal native division-selection leaf; preserve published Surface bundle mode and cost records.

Interface review at `fb0400eadaecfda03c3067ff593f0d797baee9a1`: Review generic call-site hints and optional WavPack bit-writer/provider sources; existing Surface/Core signatures, C81 outcomes and grants remain compatible.

Interface review at `2859a14942669ca1154a1fe87659954a588593ab`: Reviewed the bounded private call inlining plan and native instruction hints. The C81 call and ownership semantics are unchanged.

Interface review at `b093fda76d9dfd6fd58088d97dbb17fdd30c5d7d`: Retain Core owner 17f and its independently qualified 11e/807e composition alongside the exact optional WavPack family and joined registry. C81 signatures, ownership, outcomes and Surface grants remain compatible.


Interface review at `978b49605a3c2747df3ff4eead28a1b210f99797`: Reviewed staged foreign record returns, cross-root provider names and repeated immutable byte captures in joined workers.

Interface review at `3ae214c1ab5266326e75a55a4d4d1f7e6224d156`: Review the literal Core C82 provider and shared-byte edition, the bounded Sun Raster byte-extent helper, and the qualified WavPack unary edit. Surface scalar admission and declaring-module grants remain separate and compatible.

Interface review at `6a7b7a56d0106a1ab79e573733b0815f32204149`: Review C82 Core and its qualified codec callers alongside peer 696cbf2f. Retain the private Surface terminal-tail flag as default-off and preserve the distinct 225-case Core and 221-case peer issuers; normal scalar admission and grants remain compatible.

Interface review at `b5c39cf524371a22ba7f6c7179cfa6a43f317299`: Reviewed b5c39cf5: byte-view transfer/join definitions moved verbatim to FixedByteFacts with unchanged graph solver; fixed-byte and collection receivers preserve their algorithms and expectations with adjusted roots. Include direct definition/unit/integration/model paths. Public language contracts, grammar, native ABI and admission remain unchanged.

Interface review at `904b23f05ffc209610ec3ebcb64050443a7d44b6`: Reviewed linked storage vocabulary, shared checked procedures and word operations, call-window operands, frame admission, host grants and C export behavior. Compared all 944 pre-existing Core source cases with the previous compiler.

Interface review at `a150d7a896753fad8322ed65aad2440016a7fb4f`: Reviewed canonical procedure syntax, nominal and value bindings, protocol grants, specialized scheduler and general worker lowering, host observations and source diagnostics. Verified previous admission across 946 inputs, all 48 service receipts, joined workers, aggregate-owner disposal, byte regions and callable ABI behavior.

Interface review at `c8910768f30ffa5263e71ea4bf93d88b5a962e56`: Reviewed checked occupancy, per-procedure frame and tail lowering, fork observations, saved-bank disposal, the shared C worker emitter and host packaging. Surface scalar and byte bindings retain their existing conventions.

Interface review at `14afdc770f9ed6c4657c0d587d4ed8b37cc5f9dd`: Reviewed the checked-IR pass pipeline, width and slot-footprint proofs, guarded loop plans, saved-bank reachability and C and Rust consumers. Surface supplies the same Core slots and success and refusal edges.

Interface review at `a6e1dd226cb0fc0dfdcfd481ddb34576034828cf`: Reviewed the shared Core grammar, checked procedure graph, optimizer, frame lowering, C and Rust exports, and their integration fixtures.

Interface review at `ec736c4dbcc0439be3094081557b37f1daff1a67`: Reviewed checked worker prototypes, foreign provider argument binding, name collisions and exit publication for C87. Surface emits the same Core signatures.

Interface review at `fdfc3392e78fa2480e9a719ca24c4961650e95bf`: Reviewed shared public host admission, copied-buffer scratch, native and reference row observation, named frame expansion, and the maintained proof clients on the checked Core graph.

Interface review at `72a4308f28988c7e64fe4ad9d4c621d3e26853e1`: Reviewed scalar SSA admission, typed operands, success/refusal/preflight call arguments, coalesced frame lowering and the unchanged Surface and host bindings in VC-002 and VC-005.

Interface review at `4c581374737dd17629de99ebca02b7e779fdaf0d`: Reviewed scalar SSA name resolution, graph-local reachability and call sites, shared batch table preparation and field identity. Core admission, frame ABI and Surface contracts are preserved.

Interface review at `4f27667227d11d740ce7235755a1de161657a5ce`: Reviewed native module and worker ABI ownership, Rust function and table rendering, certified loop selection, shared call discovery and reference frame and operand proofs. Surface syntax, observable execution and host interfaces retain their existing contracts.

Interface review at `38c09ed75dc0350f782e9ee409e4ac9c8a2aa33f`: Reviewed checked bounds edges, stdlib compression layout and exit contexts, native hardware plan selection and Surface operation emission. Public declaration and host contracts retain their previous meaning.

Interface review at `5e5d93664e5a0271e271516efb8622554797c4ca`: Reviewed canonical module selection in native C exports, selected-module origins, and independent declaring-module grants. The portable Surface connector uses the existing graph.

Interface review at `50ce808d75525305c83dcb8a81d6a78e2ad64e2f`: Reviewed optional module resolution and explicit declaring-file grants through native executables and exports. The portable Surface connector retains its checked graph.

Core VC-013 adds private, module-authorized inline assembly over words and call-scoped byte views. Supported native targets execute the selected ISA instructions. Unsupported targets and Reference take the declared refusal exit. Surface emits its existing portable Core procedures and grants no assembly authority.

Interface review at `129dfc3d5861d93250c23387cac63a4d62cec6d9`: Reviewed VC-013 typed ISA operands, per-module assembly authority, target selection, portable refusal and direct hash/checksum implementations. Surface retains its existing portable connector.

Interface review at `9dbefbed0c45cd942b65196552c7b795589418f3`: Reviewed typed ambient floating instructions and host grants at 9dbefbed0. Surface scalar and outcome connectors use their ordinary checked operations.

Interface review at `9d45eef0709a2c78a67d60d2c8d435ccca307fbd`: Reviewed behavior-preserving cleanup of checked Surface program/provider interfaces, Core loop emitters and shared byte lane matching. Core and Surface admission, signatures and host authority stay compatible.

Interface review at `460ef0c327f0155e24c9d2eb1840755384836c36`: Reviewed shared certified fact transfer, direct formal projection, literal-mode wrappers and native build declarations. Existing Core and Surface signatures, refusal behavior and generated code are preserved.

Interface review at `519933ba89830c9c428f4ff6e5cf67a7a9675f9e`: Reviewed VC-007, VC-008 and VC-019 for inferred predicates, worker refusals, exact dispatch and source declaration queries. Surface retains its concrete calling convention.

Interface review at `4f3123a1fca496732547c0f283c8ba7db902e6f7`: Reviewed shared-borrow lowering3599b2de7: source ref.local/ref.field resolution, loan-origin checks, value-at-place Reference reads, borrowed-use optimizer and native projections preserve VC-002/005/013/016 and existing Surface span/byte signatures. Incoming shared references pass their pointer by value; public C entry admission and runtime span guards are unchanged. Added Optimize/Borrows to the reviewed inventory. Finite conformance and fresh Surface qualification remain separate evidence.

Interface review at `19c22c64f69e18d2a05ac0156e7523279ef54b34`: Reviewed place occupancy and last-use loans, named alternatives and their active payloads, static type-use and key-policy selection, checked byte-window roots and extents, both native emitters and the Surface provider binding.

Interface review at `9ef5f6d47e20142bdc4f0120a35f9e8a59aa2239`: Reviewed optional hostView classification at 9ef5f6d47, both query serializers, existing visibility rules and the new unused/empty/ordinary/private-resource fixtures. Fourteen baseline and fourteen candidate queries preserve all facts except the positive host marker; no checker, ABI, layout or Source admission change.

Interface review at `f22aa58bcc3c0d7627ca2788c057e9e15f75f45f`: Reviewed f22aa58bc host destination-only scalar footprint and reference slot-preservation proof; frozen 38377c6f2 host/read/writeback controls and input-only receiver. Existing Core implementation since 9ef5f6d is otherwise unchanged; Source grammar, host ABI, grants, numeric and outcome guards remain compatible. Executable qualification pending.

Interface review at `399b925093b9a9c90461153f3d9a88c225d51051`: Reviewed host scalar preservation f22aa58bc and frozen38377c6f2 controls, plus test-only corrections00e21e8e9/399b92509 under existing live/copy-permission and writable-place rules. Focused18 Reference/4 named/8refusal and native C regressions pass with actual d1c compiler code; only check.py differs for that native run. Source grammar, ABI, grants and guards remain compatible; safe Rust ordering pending.



Interface review at `a932be806c0bb39738e2c25871b08456bf87cef2`: Reviewed VC-003/005/007 borrowed case exits and loan origins, typed reads, concrete and generic copy/forget obligations, default resident cloning and byte-window bounds in C, safe Rust and Reference. Each projected query group carries an independent proof, including the wide-view controls. Surface keeps its declared host and outcome interfaces.

Interface review at `d849cd99a4ea858dd157f01205877370f6e8599e`: Reviewed merged affine extent and word-preflight lowering, copied-owner allocation policy and reserved C wrapper symbol; current masks, val, grants and custody remain compatible at d849

Interface review at `de8a09f8671eff5182afd40a71cf24d6f362dd7f`: Reviewed native checked slot-state custody, stable copied-input workspaces and bounded Rust host text equality. Surface keeps its scalar and borrowed export contracts.

Interface review at `ab475fd596d40c9e5b9fe0551f4244be7739d19f`: Reviewed the native wrapper namespace together with checked slot-state ownership, disjoint snapshot workspaces and Rust text equality. The Surface export rules remain compatible.

Interface review at `ac08284fb4ea051b5fe358ba8f5e0664868d46ab`: Reviewed merged VC-002 unit-latch premises, native slot-state custody, disjoint copied-owner workspaces and generic Rust text/name migration; Surface scalar, borrowed and original-object host contracts remain compatible

Interface review at `600e35227e3992029c28c248139f393f2dda5c34`: Reviewed merge600e35227 and incoming aafe65571 private disjoint-copy/workspace C changes plus guard-page tests. Six targets and five focused copy, workspace, copied-owner, bounds and host/Rust-FFI checks pass; public grammar, custody, snapshots, masks and ABI remain compatible. R2 evidence keeps actual b985 tool pins; package-compiler work is not included.


Interface review at `4bbe67c9b3fc8ce5078574ce997d6e4218675ecc`: Reviewed checked package admission, semantic permissions, optional effect propagation, checked body imports, native linkage and host grants. Existing Surface file entry points and C host signatures retain their behavior. Reviewed the intervening allocation and snapshot-copy helpers.

Interface review at `0bb7d3918f2213da4be40626d1f3fe17dc5c2e16`: Reviewed package-capable Core at merge 05ad2fed8; full Core tree is identical at this review. Seven targets, theorem audit and seven package/ordinary checks pass. A fresh selected-nine Surface replay preserves ordinary masks, Result2 ABI, value-input snapshots, grants and cleanup. Warm package source locations refresh 4 to 5 with 24 unchanged native observations. Packages remain a separate trusted-product profile; historical R2 tools retain b985 pins.

Interface review at `0b3fd1b745eee48000fc84bc73769fd561afe95a`: Reviewed merged540c6c0c6 and private-helper grouping through8d184e640: native closure/object ownership and paired driver inputs preserve ordinary Surface queries, snapshots, Result2 and grants. Actual540c seven targets/eight checks pass; separate Source0b3 client smoke83 actors8Reference24native6grant denials/retirements passes. Internal custody collector remains nonpublic and native rendering/linking trusted. No language contract revision change.

Interface review at `ecc7f8a2213162ea53d84553595a6bb1568e8e24`: Review the native Rust borrowing interface, synchronous host projections, shared and mutable slices, exit-specific scalar fields and pre-call floating-control admission. Surface source and checked declarations keep their existing meaning.

Interface review at `122688c04fb99aa0986a42c044119e5aec325048`: VC-013 concrete Rust bindings may borrow declared members using target-checked offsets and strides; computed getters retain their effects, and Surface syntax, Core outcomes and the public host contract remain compatible.

Interface review at `e2935a7ed4f6cb4cda3db9054166d49cebfe7eb5`: Review VC-013 typed native member loads, layout selection and the common byte-length comparison. Surface syntax and both borrowed result exits keep their existing contracts.

Interface review at `5f9fe9f3f78412a08fb10f92cf1cb1fa4e65b97e`: Review the slot-effect proof split, word-sized occupancy masks and earlier release of exhausted B-tree iterators. Core admission, the Surface interface and append outcomes retain their existing semantics.

Interface review at `7b2775ce60963cd905cb02a9e24a865fc50a60d0`: Reviewed borrowed BTreeMap removal and shared and mutable slice endpoints through 7b2775ce6. The projected-key answer preserves the original slice anchor. Existing custody, disjointness and disposal rules apply. Surface grammar, lowering and admission are unaffected.

Interface review at `88a159914ece478a09eb473f6bd6564b6542001d`: Reviewed borrowed hash removal, shared HashMap cursor projections and consuming map projections. Existing loan origins, resident transfer, disposal and empty-only release apply. Surface grammar and admission are unaffected.

Interface review at `68f42995960ba7739fc9e9ab1f947d41acfbc03b`: Reviewed borrowed deque membership, stateful key projection and explicit key settlement. Existing custody and ordinary refusal rules apply. Surface grammar and lowering are compatible.

Interface review at `d613bf86e98e7a44a9f9ddd4df96eb2e7d706096`: Reviewed nominal receiver calls and package admission dependencies, original resource duties and caller-visible projections under VC-004, VC-007 and VC-012. Surface providers keep their supported syntax and scalar ABI.

Interface review at `6739a3408775923a13abf491cdadc122b3de94f5`: Reviewed declared-order mutable slice sorting and rank selection, original resident custody and the scalar provider boundary. Contract 110 Surface admission and its pending runtime work remain separately recorded.

Interface review at `7b3843240dfb482e4915e6b2b1a1e1022db39541`: Reviewed whole-vector borrows, checked mutable predicates and projected-key settlement in the standard library against the two independent conformance fixtures. Surface providers retain their scalar interface.

Interface review at `86300788be069e6f296f1233f171f83c0b130e08`: Reviewed partial receiver selection, generic requirement projection, lexical visibility and exact-override controls. The existing Surface provider profile continues to submit concrete applications to Core.

Interface review at `4388b2d6c1550d231bc3f4bbb15ed12282051cab`: Reviewed callback fault classification, guarded disposal inference, public and lexical declarations, the site and forwarding proofs, the expected public JSON, and native source and package controls. Surface preserves the metadata within its existing provider profile.

Interface review at `48ee9ea173ce7321427f14081b182f074b37d02d`: Reviewed the combined #7 source at 48ee9ea173 with Shahzad: zero-reserve hash custody and refusal, checked UTF-8 edits and UTF-16 conversion, and shared vector comparison and settlement. The compaction selector and reference proof preserve vacancies across disjoint instructions on both call exits for every element type. The Surface provider boundary requires separate binding qualification.

## Captured-root ordering composition — editorial evidence update

Draft126/contract137 is unchanged. Existing S-LIBRARY-010 composes with the
ordering policy over36 explicitly reused stable histories (180 Reference/360
safe-native observations). Both selected APIs match. Eager prefetch differs and
Source adds nine tokens; callback/error/fullword parity and whole-agent gates
remain open. Core/ABI/source-review lock and language rules are unchanged.

## Draft127 / contract138 — indexed host capture initialization

S-LIBRARY-011 admits one incoming-root record selection inside a leading capture.
Index/get traps settle current receiver temporaries then only prior live captures;
failed destinations remain vacant. Existing scope/escape fences persist. The old
indexed initializer refusal is deliberately promoted while its complete malformed
Row-as-slice recipe now refuses S_TYPE; frozen inputs/forecast remain unchanged.
Both specs review existing Core get/field/clear/frame behavior; Core source/ABI/
review lock and parser grammar productions are unchanged. Actual finite Source/
Reference/native gates and their limits are linked from the indexed corpus.

## Draft128 / contract139 — full-word numeric domains and exact tool JSON

S-NUMERIC-001 admits ordinary named nonnegative domains/literals through the
unsigned word ceiling, preserving checked carry/high-product/intermediate failures
and narrow Core/API bytes. S-TOOL-001 uses decimal strings outside the interoperable
JSON integer interval before API hashing; CLI input preserves S_INPUT/exit2.
Raw Core observation JSON, ABI, count/rawadapter/capacity limits and reviewed
Core source remain unchanged. Old u32 budget forecasts are explicitly adopted
without altering frozen original fixtures. Both specs review existing Core
arithmetic/frames; no new source-lock, default type or native proof.

## Draft129 / contract140 — checked division and remainder

S-NUMERIC-002 admits proposed /,% syntax with floor/remainder semantics for
nonnegative named domains, using existing divmod. Fresh temporary outputs stay
vacant on refusal; only selected Source result receives its domain guard. Both
constant operands with zero divisor refuse S_CONSTANT; dynamic-left/literal-zero
traps after evaluation. Old division forecasts are explicitly adopted without
altering frozen corpus bytes. Core source/ABI/wire/review lock and count/capacity
limits remain unchanged; both specs record finite original and informed evidence
separately, not a native theorem.

## Correction within draft129 / contract140 — operation-constant bounds

A contextual nominal operand type does not bound an unstored operation constant.
S-NUMERIC-001 already requires checked mathematical arithmetic; implementation
overflow-elision proofs now conservatively cover actual integer constants on both
sides. Old fitting-constant Core/API bytes and zero-product validity remain.
Both specs clarify this proof premise and preserve the pre-fix wrong results and
separate informed regression. No grammar, contract/default, Core/ABI/wire/source-
review or count/capacity change is introduced; the paired edition is retained.

Interface review at `1f4112d80571ffc2254adce29d09cc8e42da234d`: Reviewed merged Core IR occupancy/cleanup projections, sparse SSA/window checks, loader/native publication and unchanged word/value-header ABI at 1f4112d80; local Core build/audit and bounded Source/native/publication checks pass. Historical old-tool receipts remain separate; this review is not native refinement.

Interface review at `16c39a49def8fce1bc647b50ca520ad750fb9918`: Reviewed private-resource module dispatch at181f3e9e3 and informed privacy-control adoption f09736669; fresh incremental Core build0, regression0 with ten expected statuses. Existing defining-module resource opacity, checker, ABI and proof rules unchanged. Source owned-product generator remains internal/unadmitted.

Interface review at `0f2b616e4ea09b4beb36c396339748c3de710151`: Reviewed mixed package admission, logical and physical origins, word refinement checks, linked calls and native worker placement. The preceding value-input reuse in KeyLower retains checked input copies. The paired references preserve the existing task and host boundaries.

Interface review at `743482d48e89e9d6266e8a37bcd01023fd46b928`: Reviewed shared nominal resolution, direct call exits, result publication, and the admission proof that excludes unreachable explicit faults in split-exit Surface procedures. Worker restrictions still check other faulting operations and foreign calls. Concrete specialization retains the proved fact on the corresponding cloned body.

Interface review at `47c53534060720ea53b797b1bc61547bba5d040b`: Reviewed package host range checks in native and Reference execution. A raw host entry checks the declared nominal intervals and active constructor before it publishes outputs or enters a body. Internal Surface calls reuse the checked caller and callee contracts. The worker ABI and existing Core-only package entries retain their conventions.

Interface review at `87c38d5e3d260e647c776502ad434c116b2c1989`: Reviewed native width checks at a variable offset together with shared entry refinements, result publication, task specialization, and independent nominal imports. The remaining-byte test first proves the offset lies in the view, then compares the available extent with the requested width.

Interface review at `f39b59aa57ad648df236d6fafdfb1ee21c5bf40d`: Review file-imported Surface bodies, both word return conventions, ordinary refusal, modular word arithmetic and packed byte projections through shared Core admission.

Interface review at `edc9eaf02317d6e3f0d37aa439b8b84bcb335e98`: Review same-file typed calls, retained results, and packed byte projections through shared Core admission and the production callers.

Interface review at `8007ffe2f56c44bb43abbdbfb56b1570ae351a63`: Reviewed S-MODULE-012 private owning alternatives in Resolve/Contracts and Provider/Prepare at 8007ffe2f; same-module private carriers, unchanged Core masks/variant ABI and closed-value host boundary. Added the resolver paths to the explicit source inventory.

Interface review at `3ec7f7dd0bff91b0ae26b5ba3d0289639c60e6e7`: Reviewed S-MODULE-013 at 3ec7f7dd0: named-outcome owner authority, matching public carrier visibility, resolved/forwarded carrier refusals and existing exact provider masks. Core operations, native ABI and grants remain unchanged.

Interface review at `3acda360b20788cbe240f334b7fbf89a6de455a6`: Reviewed S-MODULE-014 at 3acda360b: shared direct-call syntax eligibility, exact typed result/formal origin, mapped stored carrier and copyable prework; ordinary type/custody checks remain authoritative. No Core instruction, layout, native ABI or grant change.

Interface review at `d79b26b9d415d29d546028e7d6afbb6b292becbf`: Reviewed S-FRAME-001 physical Surface syntax, both outcome frames, generic place operations, and shared Core and package admission.

Interface review at `7d47d780ec737f8a0aedd98b4b0e47b88f67a8f4`: Reviewed integration at 7d47d780e: preserve S-MODULE-014 exact owner/result-origin checks and S-FRAME-001 physical frame admission; no overlapping semantic conflict resolution or Core ABI/grant change

Interface review at `cc01a95494090f8f486f7afa1ce218a5266f1760`: Reviewed S-FRAME-001 direct destination and guard lowering together with S-MODULE-014 owning helper resolution. Both profiles share Core admission and preserve their respective entry, exit and ownership rules.

Interface review at `ffb0b42841d92eb0c9131664f55ed6c0feefb976`: Reviewed logical signatures, failed results, scoped record ownership, projected borrows, word predicates and place iteration against Core entry and exit contracts.

Interface review at `9fb0998c74b0228dc91916775e07a0e1fa057e50`: Reviewed logical place types, call forwarding, static iteration bindings and streaming byte writes, including the short-destination failure edge.

Interface review at `fb932fd07d993cd76196568f79961a12d564d90a`: Reviewed inferred local loans, direct record field reads and borrowed result publishing against the existing Core lifetime rules.

Interface review at `073e79b2aa4f2f4041896567e49de8d95d918c3e`: Reviewed typed borrow expressions, projected field reads and exact immutable-view admission for nested position fields with ordinary state.

Interface review at `c56196cbe0a411f572cbe153d9d636471f44b8f4`: Review positioned success and failure places, named frame states, lexical type defaults, record forwarding and tuple iteration

Interface review at `7230f2f19065ad46ce45651498702a74c56b9204`: Review packed read and write sequence expansion and per-field refusal visibility

Interface review at `3396ae2166b1be2bc7370b32a963152a40025a3c`: Review direct structured operation outcomes and ordered independent scalar publication

Interface review at `a1f9720ad95a0e1b335f22746eb8922499cd9bdb`: Reviewed zero-binding immediate public owning-provider aliases in Resolve.Contracts; existing exact S-MODULE-014 custody, types, finalizers and Core ABI remain unchanged
Interface review at `d052ab0c859ab746b21cbe3458363762ab876ebe`: Review checked byte-view equality, exact quoted pattern matches and ordered guards.

Interface review at `d6665cdd90e952819fb08e087b04e98a2c2e8023`: Reviewed merged byte-view equality/ordered-guard source and exact provider aliases; preserve independently pinned runtime cohorts and unchanged alias Core ABI
Interface review at `05c8773435f4444f39c76ec30e01cbaf4c617c2b`: Review lexical checked and wrapping word arithmetic in logical Surface procedures.

Interface review at `f75ca7aa5d6b494342d7cd255949a3c898827bd0`: Reviewed combined explicit lexical arithmetic and provider-alias admission; preserve checked default, both explicit wrapping scopes and the fe3 alias runtime pin
Interface review at `65c137e4fffd885dc7c0e30bf66456ec9c8014f8`: Review declared frame calls with explicit outcomes or forwarded places.

Interface review at `679d4868282634c4d4f16e3729ad4d5a79230cc4`: Reviewed integrated explicit frame-call resolution and exact owning-provider aliases; preserve all source-pinned runtime cohorts and ABI boundaries

Interface review at `92bd466ce9179154ec38369b5087af696d81da10`: Review the ordered field cursor and per-field failure publication in S-FRAME-001

Interface review at `9789c2d0edae185538fdbc4f323ad06bf5c378f8`: Review field projection for local mobile resources and record aliases in S-FRAME-001

Interface review at `92de4397bb05257a9a5ab6f608aae60e59e13238`: Review logical provider frames, typed destructuring and static byte families

Interface review at `41c528589dd5f2d05d374ebde87e9b65946236d4`: Review checked offset tables derived from source rows

Interface review at `e907c5dbd9cf8dfccf87b5d374affa444921fb23`: Reviewed required logical scalar readonly obligations through resolved effects, strict argument remaps, retained resident callbacks and mandatory package metadata; raw Core and native ABI unchanged

Interface review at `e21733df3e5f87b1ff5b0e25a4bc93adda8fcb4d`: Reviewed imported open record shapes and scoped failure labels against their original linked Core declarations and both native targets.

Interface review at `c5be0c4123df95e308ca7e7f309c6c761a15dcf1`: Reviewed scoped record field ranges, inference sites and both cleanup paths against explicit positional bindings.

Interface review at `f70004d26b46b518fc546b8559965d0ccdc604a4`: Reviewed one-time word evaluation, empty and out-of-range membership, byte decoding, sparse comparisons and guard lowering.

Interface review at `2c17e58e9fddc533d05f3ef8664f21fd2592bf56`: Reviewed integration of required logical scalar readonly effects, hash writer edit annotation, imported/scoped record fields and quoted byte sets; preserved both teams contracts, physical frames and native ABI

Interface review at `97a656a4d4630e1d333d5bc37918474973eabd54`: Reviewed explicit and forwarded result slots, generic substitution and borrow roots, including separate storage for anonymous discards on success and recovery on refusal.

Interface review at `b6eb759c13da02fd58d5e669541f0629d139f51c`: Reviewed conditional word operands, selected-arm calls, compound assignments, branch joins and partial output publication.

Interface review at `782360a268e7fac72ea97034b4859d71eb8a17e6`: Resolve Surface storage properties using the checked type, including mutable child length and declared fields.

Interface review at `4141cf81d84c8deb37980e80bf112f0515883799`: Reviewed readonly obligations integrated with direct-call vacant locals, conditional operands and checked storage properties; original physical frames and both teams semantic clauses retained

Interface review at `c21fdb5c946b9f5222c213362b4c12af51bcd501`: Reviewed ordinary concrete-root traversal for generic readonly obligations without method bindings; preserved default instance fast path, physical frames and defensive runtime admission

Interface review at `47fd2bc43c6c8dc6528328fc4c1100bb390072d8`: Review nested field and storage-property resolution from original and opened record places.

Interface review at `9c8ef870bd93b5d1eee9036d6f66dd01de7ed580`: Review ordered literal alternatives within a single word or byte match arm.

Interface review at `b3d8c2c3cbbf613b6ae78b1b362ce8de2a13e752`: Review dispatch of a full visible frame with live inputs, vacant results and a refusal continuation.

Interface review at `0c8d8e97015214cb4816125714f7a8cfd8b538cd`: Review procedure-local inference for scalar expression tuples and join initialization.

Interface review at `85c46ef24447e5e4d43b046ff7baf8594318bfcb`: Review typed floating expressions and bit-preserving copies in logical frames

Interface review at `9a74408a178e1391d2cb8f78ac6207ff549016a8`: Reviewed readonly obligations and ordinary generic roots alongside retained nested fields, literal alternatives, complete calls, scalar tuples and typed floating expressions; both teams clauses preserved

Interface review at `ef4852be139198622b706dc971ff205f0f1d4eec`: Review floating expression results and private finite floating families in logical frames

Interface review at `820a8547c4d8616c93e65c0ec84a8fb6312837ce`: Reviewed readonly and concrete generic admission integrated with floating returns, precision families and tuple publication; preserve both teams frames, evidence pins and catalog groups

Interface review at `19f672263a59e06c211435d1b124bb18af5ebc8d`: Reviewed bounded private word-input equality inference at both Source.Module header passes, call-free local profile, explicit public/mode/result/exit policy and unchanged checked Core authority

Interface review at `3b79ca631c6b15cad2031a3af117295479060fae`: Review qualified symbols in static families and collection resize calls alongside readonly effects

Interface review at `b6fd3bc49316029cd0662464bfecf211abd35797`: S-FRAME-001 admits immutable table indexing and ordered iteration over declared rows with existing Core lookup and refusal behavior

Interface review at `cde9d46ba4425bd73b2baa11eac9d14712505dd9`: S-FRAME-001 qualifies imported declaration families, nested static selection, FFmpeg host custody and exact tiled transposes

Interface review at `223926a284c920b774468355e7977d194cefa700`: S-FRAME-001 evaluates a chained word assignment once and preserves every destination on refusal

Interface review at `ab0b244bb357c9f950c5d6995668775f6507c7da`: Reviewed S-FRAME-001 lexical procedure namespaces, Core caller linkage and 383 production modules

Interface review at `9aa4c44f47062a647a9d7d027e6869d5246a6d83`: Reviewed S-FRAME-001 statement fragments, nested caller recovery and native ownership

Interface review at `206ecef573dd86fe04b448b4b9b5da53df6f8e89`: Reviewed S-FRAME-001 direct frame-place statements, native refusal payloads and production lowering

Interface review at `2ab9bd5d3a7968c3c43cb3d069296d6b7fab2bd5`: Reviewed private header overlays together with namespace qualification, immutable table interfaces, imported declaration families and standalone frame operands; preserve both header passes and full peer interface

Interface review at `237e804d3cabdb61035875ab4859f3dc6314d5bd`: Reviewed direct parameter groups, foreign signatures, named call frames and 648 migrated modules

Interface review at `a3a9ebe41c030c3e2ea17b1a2b1b8659c4584550`: Reviewed named inputs and modes in logical call expressions

Interface review at `d96abafca001df7fa86d5d8268cd07d9f7e5e464`: Reviewed bounded private header overlays together with direct parameter groups and named logical call input forwarding; preserve provider interfaces and both original header passes

Interface review at `c1db618195c75b2722138f6a0eb7bdeb60e0c4d0`: Reviewed S-MODULE-015 exact stored nominal input admission, shape-versus-provider mapping, one-owner limits and existing transfer/selected cleanup without Core instruction or ABI changes

Interface review at `0999ace92e40e8c7dd899fab5d49232480e05242`: Reviewed S-OUTCOME-014 explicit return normalization, authored statement sites, arm/spawn nesting budgets and unchanged return/selected cleanup lowering

Interface review at `c4e3e97f09fc295b24a2a580b814f2f22621fd59`: Reviewed S-MODULE-016 public Source-only policy admission, root/imported publicNames, exact stored mapping and existing closed APIs, transfer/finalizer authority and native S_ENTRY without Core ABI changes

Editorial evidence follow-up to D256/C268: shared-policy normal edit/Core gate
passes 39 expected statuses at `9e6d4027c`; actual candidate saved-phase replay
plus a separate narrowed control passes 40 Reference / 80 native observations at
`35f39076e`. Input-evaluation/finalizer rules and Core contracts are unchanged;
no edition/contract bump or interface-lock refresh is required for these finite
receipts. General editor, captured-basis, cost and native-proof limits remain.

Interface review at `05af412ca0f5bb3aec144cd6c9dff857e13a86e3`: Reviewed S-MODULE-017 optional-owner shape: existential ordinary owner with per-arm owner/field bounds, exact stored mapping, existing conditional cleanup and unchanged copyable sums, closure/modes/ABI

Interface review at `7ad8526b1d3b552305653f8f1e0c9f288a284b6d`: Reviewed S-MODULE-018 private exact stored-envelope returns, explicit formal origins, scalar prefix eligibility and unchanged Core call/cleanup boundaries

Interface review at `71188affb74724e1adf06cf2445fa10b6fa7849f`: Reviewed S-MODULE-019 exact private Source returned-call signatures, formal origins and existing acyclic/depth and custody authority

Interface review at `f3c0b31ec48d5437bccb89efe6f5c0555266efa7`: Reviewed S-MODULE-020 public-nominal formal return deferral and exact typed custody authority; retained private profiles and reviewed additive std/adler32 from the port merge

Interface review at `82150a15f61c8881e9b9337051e61655427b2a88`: Reviewed S-MODULE-021 checker operand identities, immediate selected cleanup and shared lowering plans in both Source routes; unchanged Core representation and ABI; focused37 and independent runtime1034 pass at recorded pins

Interface review at `112518708ac64f2e81d1721285791b66cdfad5ce`: Reviewed S-MODULE-022 exact Source return composition plus 4a/5b1 ambient AST, parser, serialization, native ABI/runtime and retained floating inputs; local GCC/Clang ambient, collision admission and affected44 checks pass at048d; original full2867/runtime48/96 remain separately pinned

Interface review at `cbce6d2a2e428c1be2ecfe7c93f7c328a96afa3c`: Reviewed outermost iteration-body exact acquisition capability, explicit ordinary-edge settlement and unchanged lowering; imperative helper resolves compile growth without relaxed admission; corrected76/cyclic Core/54 Reference/108native pass at their recorded pins

Post-qualification source review: `0431a0fa1` adds conditional RISC-V FLEN>=64
rounding/status CSR transport. Its local execution/cross-build remains unrun.
Six new/changed std sources and the host GCC floating fixture pass separately
after merge; those checks do not requalify earlier lifecycle histories.

Interface review at `9855f0f61afafd1a3cddda47d060771392a611f0`: Reviewed conditional RISC-V rounding/status CSR path0431 and six std source additions; std admission and host GCC fixture pass separately, RISC-V execution/cross-build unrun; retain earlier S013 and full2867 qualification pins

Interface review at `60c8cdd4414224be45f11816b62b74755ee983fc`: Reviewed 906670 typed logical ambient calls/shared parser and6fe09 input-kind inference, exact signatures/range guards/native casts/serialization; all5tools, GCC/Clang ambient and affected76 pass separately at60c8; prior S013 lifecycle/full2867 pins preserved

Interface review at `656f99cc947bf87b48d4ab44b83a1f7c376206fe`: Reviewed S-OWNER-014 exact canonical sum and every-arm scalar publication predicate; S013 custody/body/family gates and existing Core lowering/ABI unchanged; corrected focused79, runtime148 expected/24Reference48native and corrected full2874 retain distinct source pins and first failures

Interface review at `5aea28fa3f8ffd33d186d213790f4dc7e217db1b`: Reviewed dff9 native Region Plan/Emit and WorkerBody dispatch: explicit region policy, geometry preflight/structured rank checks/original-worker fallback with unchanged IR/ABI/grants/proof. Merged6bcb build0, subsequent GCC region/default+off-contract and ambient0, affected20 pass0 at5aea; old full/conformance pins remain separate

Interface review at `98fc3a415b40ec241448c22cdfb62fbd32ce48f7`: Reviewed S015 Counts preliminary private owner-first shape deferral, Pipeline actual stored-provider identity projection and Ownership exact private prototype/result/original named take-duty eligibility. Existing lowering/IR/ABI and S013 entry/body/settlement remain; tools46f96,88focus/runtime197expected32Reference64native atcfee and separate0833/cb9 authority89/90 pass. Full2874 remains pre-slice; preserve failures/adoptions and nominal/finalizer origins

Interface review at `21aaed9e78386811ede612034815d23f5b37c102`: Reviewed S016 actual producer split/stored projections and exact Source resource/finalizer maps in new Ownership/Iteration, consumed-input versus returned-formal masks, scalar/nonproducing terminal eligibility, whole-map validity and preliminary owning-outcome count deferral with legacy S015 fallback. Corrected3555 build/focused93/runtime197expected32Reference64native/full2883 pass; preserve050564 first failures, dde3 explicitByte fixture correction,9probes and original five blobs. No CoreIR/ABI/proof change.

Interface review at `773f6726cee0a7ff7923ada9784d5373d62e6f17`: Reviewed incoming shared std/crc16.vive and crc_msb.vive after ports-only773f merge; 4 actual library/consumer admissions0 on unchanged3555tools. No compiler/runtime/IR/ABI or language rule change; preserve D269/C281 and premerge3555 full2883/privatephase runtime pins, no new native/performance claim.

Interface review at `d0de5b37286ce69458e55a4a105a8dca83ef1f9c`: Review designated using finalizer complete Result linearity at 40b77: early Source refusal on either owning arm, explicit transfer and copyable payload controls, unchanged Core IR ABI and phase classifier

Interface review at `0fb5a2160c7e83031594cd8f9c2c2b94711b21e1`: Review closed private numeric template schemes, per-call constraints, guarded closed bodies, metadata, package lexical binders and encoded workers; preserve monomorphic and public ABI authority. Include canonical D271 grouped floating predicates and unsigned conversion source plus focused integration receipts.

Interface review at `283d2808bda409c3a2c6d9516323dc6dea100801`: Reviewed b824 native integer-result typing, ambient parser and C word rendering; local Linux GCC conversion/grouped checks retained separately

Interface review at `8a244dfc3cbac3df68c10d1e8385cc3881533454`: Reviewed e659 checked unsigned32 truncation,6676 signed native exponent inputs and existing i32 word guards; corrected Surface region fallback description, retained RV64D scope, added existing scale oracle to source review

Interface review at `62b6cff75d5b17339f7bd08e9711523d13e3eb54`: Reviewed45a7 closed scalar auxiliary contracts, distinct T/closed constraint cells, private input discovery and exact nominal keys; expanded review coverage to three existing inference files. Finite runtime/full/package/archive evidence stays separately pinned

Interface review at `a1a8af4091738d1dec85aa40034619c57707fa7e`: Reviewed Source-only public numeric schemes, canonical auxiliary closure, lexical and pure-callee preflight, separate scheme API/context and legacy CheckedModule constructors atc702; added existing Interface/Context readers to review coverage. Retain targeted qualification and incomplete full separately

Interface review at `3672021abd9cd9462dc85a94515b0b55ff763192`: Reviewed b87 returned-match normalization, distinct authored-arrow return sites and outer statement heads, unchanged Scope/custody/lowering and depth budgets; include existing SyntaxJson reader in source coverage. Source/Core/native finite gates remain separate from unresolved full459

Interface review at `2f52782fd60907863114e48cd68e123b80f192a7`: Reviewed363f91e07 floating bit transport builtin/fallback and embedding controls; preserves existing exact bit transport and native evaluation-mode contract. Incoming FFmpeg paths remain separately qualified. Returned-match Source/Core/ABI unchanged

Interface review at `f46413bb6f1f6f7833ece434d4833d5b2d2778dc`: Review S-OUTCOME-016 scalar match AST, all visitors, known result contexts, explicit profile fences, selected vacant-slot writes and conservative joins; retain existing Core IR/ABI and finite numeric/effect evidence

Interface review at `ccf82ac86e3df71936778f7e828b95639bd794e3`: Review S-INFER-003 all-arm template scopes and clone/call accounting plus pure scalar-payload Result intermediate/helper-result admission; retain scalar parameters, exact nominal specialization and transitive effect/provider refusals. Full2946 and runtime108 observed at5b8/tools e0d.

Interface review at `30989205003c247bfb530c08f108140900283e2a`: Review S-OUTCOME-017 mandatory whole-helper purity derivation, expression-match discovery, exact typed empty-flow ownership walks and generated-instance custody coverage; retain ordinary producer/finalizer mappings, existing emitter and no direct live-duty join. Qualified build/raw/focused/runtime pins are separate from prior full.

Interface review at `7d4c04a08f76d2bfdc5a3d43644addc1c563525d`: Reviewed framed call scope and argument modes, both result lists, scoped refusal handlers, C record mappings and invalidation, native export interfaces, library ownership and traversal, and region legality and reporting.

Interface review at `c5f23bb022ed4d7be2962553643ebb62c587925a`: Review incoming Core interfaces, exact Surface site purity and ordered duty checks, scalar cleanup snapshots and native link freshness; preserve earlier profile and theorem limits

Interface review at `7bdf6514f3305c8ede760a83a0d7312a76e347f0`: Reviewed merged duty-free scalar helpers, checked call metadata and import reuse, package headers, invariant loop guards and mutable row loans. Linked the package header command and identified the frozen region source paths at their original review revision.

Interface review at `b544d62e82b749b28c1184be58baa3a960aaf7bc`: Reviewed cached frame headers and package layout expansion. Visibility diagnostics retain the authored site of a private C binding, and expanded package declarations retain their logical call contracts.

Interface review at `68d06c8a295fe95e6f6af6526170b2aca3c8d11b`: Reconcile S018 with peer cached frame headers, deferred typed calls, package C headers and expanded logical contracts at merged68d06c8a2; preserve both review histories, exact modes/exits and all prior evidence pins

Interface review at `67f2e8300eef0a7cdea148cdca4f447477d6f6be`: Reviewed package lookups shared across signature scopes and demand-driven inference for incomplete frame headers and fresh call destinations. Complete declarations carry their existing modes and ordered exits through package expansion.

Interface review at `f279772d50cbcfd61c9dd3a6711014d4227dba3f`: Reviewed the merged D282/C294 admission rules for pure scalar matches with unchanged duties alongside demand-driven framed call inference and shared package lookups.

Interface review at `f6fba125aacc7475566da9dd2f1879ec5fb1f2b8`: Review exact private formal-cell inference, lazy relay collection, demand-driven Source header caching and shared call resolution; preserve explicit modes, readonly effects, both exits and pinned native/full qualifications

Interface review at `c12a744038964640a0ee3bf30e80981ebeb1152a`: Reviewed S-OUTCOME-019 per-duty list eligibility, exact ordered state and unchanged emitter snapshots; preserved existing count-four adoption and actual independent native module exports

Interface review at `232ccb688946e775bffa1212875009db01bfff3d`: Reviewed file-local imports, checked shared readers, typed calls and bounds provenance after merging ordinary duty lists

Interface review at `5e46cc839aa2b64cb3b290e502cc69e5db879c2c`: Reviewed S020 policy-bearing state, exact scalar cleanup snapshots, structured-call intake and bounded resource-free record-vector implementation; native record qualification remains separately pending

Interface review at `7dd48a32f46b1506efc5e3c151a78ded80170a17`: Reviewed S021 closed record layouts, full vacant vector joins, exact arities and recursive selected-value guards; preserved provider-free flat ABI, provider-bound gates and scalar resource-site certificates

Interface review at `68cb8d0f2cd6d18ce2d8f1a905e1c0a35e2c4016`: Review S022 exact arm anchors, known-context preservation and unchanged Core joins after finite Source/Core/Reference/native qualification

Interface review at `25a9184eff344e1c787f4657aee3a311a4df56ac`: Review model/syntax/import split through0c8e1108e merged25a with unchanged S022 semantics; all-five build160focused and three-cell Reference/native intake pass at25a

Interface review at `88e69f665b2f9d968420ac0b96258533b1498e09`: Review S023 shared field/result copyability and four aligned elaboration/lowering paths;164focused,92Reference/native commands and fresh2981 full pass, with original API/parser-import failures retained

Interface review at `58db098a5b9c91a4214d0bf4ae55936e6c11f94c`: Review S024 structural record shape and mandatory one-owner policy-free site certificate; source/Core/raw baseline and corrected targeted/native lifecycle checks pass, full/archive refresh deferred

Interface review at `3ffeb36316af56f841a105a5dcaa862af6dfe60d`: Reviewed ambient binary16 interchange, strict floating environment and native cast rendering against the paired references

Interface review at `8a0941daf8cde106486f1cf1356be6a76d09c8de`: Reviewed ambient binary16 interchange, strict floating environment and native cast rendering against the paired references

Interface review at `ba3b7fbc1e3a5726e3b97ed567a72a405f67809f`: Reviewed merged binary16 interchange contracts and S024 record-site authority; integrated build, focused15 and runtime72 pass at ba3b7fbc1; existing full retains its pins

Interface review at `fd8e4ab1be9e423a9f4670804086a49fafd1c3e8`: Reviewed private scalar result solver cells, parser eligibility, all explicit boundaries and cache/body dependencies; build0 focused54+15 and runtime270 with exact native/sentinel and package edit/restore pass at pinned sources

Interface review at `1af107739288014c56b89584541250b4ea239389`: Reviewed required package scheme definition authority, consumer-owned instances, no-summary artifacts and semantic body invalidation; actual115 runtime plus zero7 and exact private/malformed controls pass at recorded pins

Interface review at `81baeb9179b27bad09e6b788fbd44e7c522b8bc1`: Reviewed restoration of early explicit access-mode result refusal after full stopped on one exact owner diagnostic; all-five build and35 focused original/inference/package methods pass at81baeb917

Interface review at `15b524e911de66f837164aec004069a2c1275ea3`: Reviewed package signature source/artifact normal admission, every required definition, canonical keys, private exclusions and checked effects; build0 focused46 and freshness5 plus peer port-only smoke3 pass at recorded pins

Interface review at `a863adadc2f120b92ae60f4691ac92019b92be0f`: Review S-INFER-006 intrinsic Bool package auxiliary eligibility, frozen exact-typed controls and unchanged Core transport

Interface review at `3629b7f03b1e25c38efacc07b3abc360b6350bcd`: Review S-INFER-007 independent numeric request and fixed Bool result plans across Source, discovery, package and matched native wrappers

Editorial standard-module note at paired D295/C307: maintained ordinary
std.order uses the existing numeric scheme/result rules and guarded word
transport. Both references link its finite importing-application qualification.
No language permission, grammar, Core operation or ABI changes; edition and
contract revision remain unchanged.

Interface review at `3b74c41b9948def9d06ca027f16f00062c48f48c`: Review ordinary std.order Source, importing client and finite source-absent/native qualification; no language/Core ABI change

Interface review at `4d36953ddcf0930d68d2302773187f7662d8fd90`: Review S-OUTCOME-025 structural outcome shape, exact typed-site custody and frozen real-resource/metadata refusal fixtures

Interface review at `2a6e02076a3bf694e2b694b976d05c7369b54502`: Review S-OUTCOME-026 existing ordered duty snapshot/count permission, exact two historical adoptions and frozen real-resource controls

Interface review at `f0ef9c9c55c0c0ef4d37c273b66d8e9bef6fb171`: Review S027 same-graph FailureScopes transport, exact compound policy sites and unchanged Core cleanup against frozen actors and runtime

Interface review at `b406e97c0f79ce8c64a208442599f151012accfc`: Review S028 exact modular scope route, separate qualified Err cleanup correction, canonical worker finalizer and preserved default/count/while guards

Interface review at `a3afc0a1b5da33054b09c2f70ae679b37f6dbe5b`: Review S029 counted profile plus exact outer-count body context, unchanged acquisition/backedge rules, independent loop boundaries and runtime

Interface review at `eafe5d024d10d84c392c0eeadff3d8161ca100c6`: Review S030 one pure closure checker with Ownership closed-value predicate, unchanged scalar parameters/default numeric semantics and real default/refusal/native evidence

Interface review at `44c262b147fe0c69bfa264d1dc7143ec2db119fd`: Review S031 independent scalar parameter default, real declaration value-mode opt-in, exact old actor adoption, snapshots and unchanged Core transport

Interface review at `542d39af1c82ee0f144505c9776a32ad9877f40c`: Review S032 private closed callers, whole-body purity and exact historical adoptions

Interface review at `1a0a28fdfc523e1d793fb7a6e7bf9fc4aad57191`: Review S033 shared record payload eligibility, exact resource site checks and independent consumers

Interface review at `167a3e36ece450636c3d6aaa369eedf2d09d1757`: Review S-LIBRARY-021 exact checked pair mapping, local Duty alias guards and unchanged single-owner defaults

Interface review at `145b0ba3bea0446dc72f905c82b84be30f82fbe4`: Review S-LIBRARY-022 typed forwarder closure, exact retained-formal origins and existing export aliases

Interface review at `29a2b5e80df61d12d546a10204a7e9eaf2eb63ba`: Review relative provider emission path anchoring without Catalog identity or ABI changes

Interface review at `d8081e84e80f4ad0cec78ae0825148475480b87e`: Review std.vector public word/resource contracts and qualified split scope over existing Core

Interface review at `280f02752a2c59a40f93cb477dbe83644d1f7642`: Review separate vector shrink Source/observer evidence without changing the S023 contract

Interface review at `08a79ca6d65cf1f26481c531cdd5a75f2e9df48c`: Review S-LIBRARY-024 checked resource-reference mapping, readonly original-formal guard, both-exit drop before payload guards and independent vector view histories

Interface review at `ac5f4bf3ace768fe6454f9735d27a7d7399423ec`: Review S-LIBRARY-025 immutable vector capacity accessor, unchanged reference bridge, checked signatures and independent reserve/shrink/refusal histories

Interface review at `52af15019746d98bf93f2ca362a73dd7425e3913`: Review S-LIBRARY-026 named retained scalar view inputs, mapped reference index, checked word-only element borrow/read/drop and independent snapshot/refusal histories

Interface review at `7d4fc470d34bb30602a9bf31cfec2ab41a3be9c5`: Review S-LIBRARY-027 Source-only readonly first-match search, explicit failure outcomes, existing while custody, eight independent histories and finite full-word key coverage

Interface review at `9505751efc8986b7a226692738ea52de1217ca94`: Review S-LIBRARY-028 three existing Core word-instance aliases, scalar snapshots across edit/take inputs, fresh removal outputs and twelve independent mutation/refusal histories

Interface review at `2d6fdf41741ca636706b25575a80bdff8a9844a7`: Review S-LIBRARY-029 catalog-revalidated ordinary nominal resource references, exact Source identities, preserved no-loan/readonly/drop gates and matched deque/fence histories

Interface review at `95d9d2823d949f95487265066b654f5e8d5975a8`: Review S-ITER-004 one retained readonly resource count helper, unchanged canonical-family/custody/budget checks, exact endpoint/index nominal and ten matched refusal/early-return histories

Interface review at `d63f20cf95fe95d03337435d20416f195f988da7`: Review S-INFER-008 exact private readonly resource facts, explicit modes, prebody gates and independent matched histories

Interface review at `1dc8ab60d8b5035ab5047a0eb9a5456ae8e3363a`: Review S-LIBRARY-030 ordinary word deque aliases, actual Core frames and independent ring/refusal histories

Interface review at `66213059df124d937d3f7de10c13d6871552cbcc`: Review S-LIBRARY-031 fresh word replacement, explicit val copies, separate compiler/library pins and refusal histories

Interface review at `aa4473bb0a40e23a67fe737e1f230dfc4a9da79a`: Review S-TASK-002 typed complementary mutable byte tasks, immutable extent, checked join dispatch and independent phase/byte expectations

Interface review at `dc344d60aa6c6c7e4592e5332875628a8203a9c8`: Review existing S-TASK-002 imported worker composition, stale body/effect edits and actual postawait parent byte effects without semantic change

Interface review at `c7e3371d55e5d6ddb2f2b91b68b4cf9cff2f9a34`: Review S-INFER-009 explicit scalar and flat-sum query eligibility, exact resource inference and reused behavior histories

Interface review at `ea5dbdbf400c835bedcbdd204fdea6b12f957848`: Review S-LOAN-001 separate resident roles, exact parent and lexical certificates, ordered cleanup and frozen accepted/refused controls

Interface review at `d5144f0a6284ec9fa65e7994730a88930ee0cfea`: Review S-LOAN-002 provisional private resident import classification, preserved defining-module authority and exact imported scalar wrapper controls

Interface review at `80b3b8d1882ca017e6849dcfcfeb06ab92dcde7c`: Review S-LOAN-003 exact outer readonly while origins, loop custody, scalar provider isolation and independent scan controls

Interface review at `4d4c7be77bb1e3b0073dff921e95ca484d1cb8d1`: Review S-LOAN-004 exact outer count resident origins, immutable cursor, once-only endpoint and explicit prior count refusal adoption

Interface review at `caeb786abc4f506c386e0b406a80adf5dadf6084`: Review Source-only private resident std.vector.find implementation, preserved public contracts and frozen API/native controls

Interface review at `fbb9ebe6916005e8bbb84a019bc2864ac4124b63`: Review additive Source boolean vector APIs, exact predecessor contracts and separate genuine Core-refusal controls

Interface review at `1af1dffd05fea286538d73c0832d43c98768a690`: Review S-ITER-005 real-body count cap projection, preserved explicit global caps, genuine raw minimum fence and reused transfer controls

Interface review at `3c91ceaa29a42e2000133886b9ed6ec146ef4957`: Review certified copied returns, exact retained-view authority, independent snapshots and guards, and frozen return controls

Interface review at `8835909ea69e706dff99afd7b85c825714dcc62a`: Review direct scalar-leaf record result exception, unchanged loan certificates and recursive guard/copy lowering, and independent record Sources

Interface review at `e18c4d5fb4d4d4aacd5e7b406a4e7bf45555902f`: Review Source-only copied deque lookup using existing loan metadata, unchanged public contracts and frozen wrapped-ring actors

Interface review at `faa90dc776f957e160a64bde0dfa3552581df5ee`: Review actual-word property discharge, strict residual requirement decoding, and frozen Source map insertion/refusal controls

Interface review at `4243565258b79d4b16ada1530d02487700726494`: Review copied numeric query lifetimes on both Core exits and the retained hash-map lookup controls

Interface review at `2961679cdde49fa1cd9f4226903c9b714190d164`: Review copied word map removal via the retained edit frame and independent map histories

Interface review at `75f53de11da83fd7313855d327c2963b0a1ef663`: Review copied word map upsert via the retained edit frame and independent map histories

Interface review at `4b4ff06acbf8673ba320c44707a9ce0461ff7403`: Review checked word map membership and emptiness via the retained probe and view frames

Interface review at `7cf79cfedc9c517e3f292748936a046a49b5e964`: Review checked word map capacity and clearing via the retained edit frames

Interface review at `26bc66d0e2bf088e2d3f45f3f40d1370799579fe`: Review checked deque edits via the retained ring frames

Interface review at `4065280726577262dfea96208d6af766150d0e2b`: Review checked deque remainder verbs via the retained ring frames

Interface review at `f4fb3459ebdb8658ffa67ef21e3fe41fef53a2c8`: Review provider-backed bytes comparison via the private prototype pattern

Interface review at `376eccd5a19bb69f4d82ddc63f15bd08164c4142`: Review checked hashmap entry procedures via the flat Removal outcome and the wordViews adapter

Interface review at `d161f5d862cdea03be034791f126c42e75336352`: Reviewed typed procedure and value contracts, recursive calls, module identities, object and allocator layouts, loans, provider and plugin ABIs, joined tasks, native projects and checked queries for draft 340. The scheduler projection and traversal models retain their own assumptions.

Interface review at `709b83b311089bd216d7e595a42d4f129d38d25e`: Reviewed typed procedures, value contracts, module identities, object and allocator layouts, interfaces, workers and multiple scoped numeric queries. Only the resident parent anchors the returned loan.

Interface review at `d0ec409937ffc2cfe3e7e001c408c73b30db6770`: Review provider-backed search queries via the private prototype pattern
Interface review at `d0ec409937ffc2cfe3e7e001c408c73b30db6770`: Review provider-backed search queries via the Words leaf profile and the private prototype pattern

Interface review at `0301ce5e0b94323555785568e10065b6b0ae7911`: Reviewed cell ownership, sparse field exchange, native layouts and provider-backed search against the typed CPU profiles.

Interface review at `ce6a6cd91304f6c84bbbb3e537874b58e91cf561`: Reviewed typed worker groups, transitive isolation and bank effects, lexical and packaged loans, per-procedure arithmetic, tool permissions and scoped package admission.

Interface review at `7afaa5d2fc54647f8ce5bafbfbbead75082e065b`: Reviewed per-exit frame facts, anchored byte fields, typed result destinations, resource and wait policies, package promises, editor holes and per-entry proof coverage for VC-003, VC-004, VC-007–009 and VC-012–013.

Interface review at `35a9be3d5671ee07b42111627675a8bfa9b7d98b`: Checked field partitions and private recursion after specialization. Reviewed the separate proof of authored return contracts for named modules and source-list packages.

Interface review at `08972e2eaf49be9054d8093d2b4daf579b6c0e42`: Reviewed scalar operand order, generic refusal, joined workers and certificate scope in both language profiles.

Interface review at `91fb6caa5fe09ad54b8d5154c591027070cf887c`: Ordered loops can use exits that preserve the live descriptor. Sparse lookup keeps its occupancy check and can read an in-bounds successor early. Neither change alters source syntax or the native calling convention.

Interface review at `3762c20126a5a14886d8cc958d38b0374b5ee14e`: Review native exports, package emission, C++ linkage and BF16 row conversion.

Interface review at `ca3802140b85997a67a21c916b7bdbb732252fa8`: Reviewed the checked integer plans and their use by the native emitter (VC-001, VC-016), the proofs for expression evaluation and control flow (VC-002, VC-015), and the ownership and scheduler proofs (VC-004, VC-008, VC-010). The plan theorem relates the selected integer operation to Reference execution. C rendering and platform execution remain trusted.

Interface review at `e527382b0bbe81170209f8dd347a00d445a01a65`: Reviewed definition-scoped arithmetic for imported families (including generated directives) and native value exports of edited inputs from source and archives (including renamed physical slots). Draft 345 records both caller migrations. Also reviewed EOF lexing, feasible refusal edges and sparse mask inference, scoped provider and scheduler state, and alignment of the graph prepared for native emission. The alignment theorem compares completed serial Reference runs.

Interface review at `91d679bda17b72f8f747b28c4a85a4161d7fdeed`: Reviewed definition-site arithmetic in generated family members and rejection of discarded by-value native edits, including the located diagnostic and caller migrations. Reviewed numeric lookahead at EOF, optimized graph validation, standalone and packaged loop reports, guarded counted products and windows, and independent packed arithmetic. The additional optimizer work retains the source contract and has its own native proof boundaries. Checked the corrected counted-spine proof for window and field selection.

Interface review at `aa8ae0b6451eb9e49b94928d9edd468ee9d4c66c`: Reviewed annotated result origins, structural key operand identities during allocation, source marker parsing, range bound capture and unavailable module diagnostics. Reviewed the new source, typing, interleaving, provider, wrapper and cost witnesses and the standalone JSON transport implementation. The application split relocates the relevant source fixtures. Reviewed the generated key snapshot and its package codec, exclusive product and array edits, inline native exports, CPU assembly alternatives, ambient floating-point helpers and region comparisons.

Interface review at `bad97e60081aa50f611c75c147c1c555df56cd0a`: Reviewed the package builder and compiler invocation for reproducible object emission. Generated C now uses the same standard-input filename across archive positions and includes that input mode in its cache key. The Lean implementation and source contracts are those reviewed at aa8ae0b645.

Interface review at `8d3aae1a3a27408b1fb93c3c47d0c1a496fde5d7`: Reviewed code family admission, lookup tables, lexical and binding resolution, field cursor capture, IEEE literals, native inline and package signatures.

Interface review at `eb11e848a68c9d0e540610792e2221764670f70f`: Verified mixed decimal scanning, the scalar fallthrough cases and the resulting continuation and specialization proofs.

Interface review at `cdc45ea65541cee7455ca4056328bdafa362774b`: Reviewed sparse and attributed code families, imported visibility, typed projections, native loans and cancellation, indexed host reads and their bounds, inference, signed literals and grant-bearing package exports.

Interface review at `c84048c1b29815b146a9c0bcbca11c56223dab39`: Reviewed byte-column lookups, static family iteration, indexed buffer edits, lexical ambient grants, retained state, result staging, embedded source boundaries, inference and package placement.

Interface review at `570319af1a2f251780e6be11f0102251a8be9592`: Reviewed both physical dispatch successors of configured total forks, local import and split-header package options, indexed borrowed sort, grouped ambient operations, macro literals, hidden source rows, embedded worker groups, ordered imports and logical header diagnostics.

Interface review at `570319af1a2f251780e6be11f0102251a8be9592`: Reviewed both physical dispatch successors of configured total forks, local import and split-header package options, indexed borrowed sort, grouped ambient operations, macro literals, hidden source rows, embedded worker groups, ordered imports and logical header diagnostics.

Interface review at `84b2aaffe96f7dabc769ac94f2672390ff8b7fa1`: Reviewed per-call banks on retained slot stores, adaptive view sorting, grouped ambient formulas, runtime-endian stores, family operands, shared span helpers, public effect reports, target variants, masked SIMD conversions, streaming package plans and cached source locations.

Interface review at `81052f82e17dabcd4f68b6d0b65d57dff95272e8`: Reviewed borrowed origins at owned positions, generated octet loans, coherent method defaults, captured view sorting, exact decimal columns, continued family rows, template declarations, package effect transport, encoded admission keys, wide masks, shared joins and rendered host wrappers.

Interface review at `c7fa0708df3fcc990e2c339f3fba5323539a8535`: Reviewed field loan timing, physical frame masks, initialized byte locals, preserved source fault names, shared spawn bounds, mixed host re-selection, typed key worker content and logical updates, family directives and argument interpolation.

Interface review at `81102ea666cd2ebdd3ca43965374cbdb1d22ddf7`: Reviewed exclusive variant positions, assembly operand markers, adapter error sites, canonical package grants, worker rebasing, dotted modules, family comments, structural key effects, the complete captured Surface library and scheduler options.

Interface review at `eb189069af63f3a047626a602c51eb406a6bc30f`: Reviewed editor diagnostics, declared fields after partial moves, family headers, method syntax, lexical call arguments, scheduler inlining and guarded scalar optimization.

Interface review at `feddad05549bd83ef1b395d41ae4549bd740ec56`: Reviewed callable grant preflight, nominal and protocol syntax, public names through specialization, imported qualifiers, advertised alias grants, retained lexical proofs and resident ranking and sorting.

Interface review at `53e04fa78b96d276979fd5c94e9db7490730ad55`: Review paired package signatures, grouped declarations, loan coordinates, service preparation, native calls and shared slices

Interface review at `f9c4afbe2a128b23834fe0bfb3db399ec65e84e2`: Review service banks and wrapper reports, package type owners and host arguments, complete callable headers, assembly and stable sorting

Interface review at `871cbd94e5e2b370a7d07ea5bf44e07d7194d618`: Review selected call authority, named permits, logical bodies, table visibility, host controls and stable sorting

Interface review at `305d989f1587d3adbd7ea896b248fa1590a96a8f`: Review direct call operands, staged results, service launches, cached keys and issued workers

Interface review at `95d3034a7361438e993700fecab73a82628511b7`: Review typed view ranges, frame operand groups, code column tuples, complete service targets and ordered queries

Interface review at `b872901fcf16e21243394ad48da7e948b1bf63ba`: Review published edits, qualified code families, native package identity, ordered cursor and dispatch outcomes

Interface review at `dac983c024fa51a496d4dd69dd6556cab07070c2`: Review grouped declarations, forwarded calls, package descriptor boundaries, lexical imports and ordered ranges

Interface review at `4f5013b61706570c85d922b261cd3fe1a3bf31e1`: Review owner exchange, borrowed windows, grant assertions, native declarations and B-tree transfers

Interface review at `df767079afcffe9852f6b12512c4d8963d607fcc`: Review exclusive child permits, native provider symbols, static codes, projected storage requests and ordered set contracts

Interface review at `37f4eb6750698e0848f5ca80b384da944eb902af`: Review child confinement, writable takes, aggregate ABI slots, projected calls, emitted providers and ordered set algebra

Interface review at `393a891b9ec2f3731bd6239174978adfeaeb6c99`: Review selected source typing, actual descriptor homes, final package layouts, emitted release and mutable B-tree traversal

Interface review at `5605b1292e454484e497e03fb66f8b060f037e2d`: Reviewed optional coverage input frames, generated structural-key call locations and public results

Interface review at `4ecb5cf5a246e302cd5bf77ea908c00abf9cee8e`: Reviewed indexed calls, family substitution, compound updates, source witnesses, and reuse of checked frames and native plans. The reader checks call order before constructing SSA.

Interface review at `55a824b2c9057058f7f53184ae3f9b2e9fa4ba51`: Reviewed the source reader for indented products. Splitting a declaration across lines now retains the same named fields for independent replay.

Interface review at `c0dbfb9d411cdd7244c8e3f77b915fef54b79972`: Reviewed VC-013 bound calls, per-invocation input checks, worker cancellation and the alignment of fresh zero-filled storage.

Interface review at `03f06a4d85037dba0bfcee9e1849f252949d3f54`: Reviewed the VC-013 owner reader against the zero-filled payload request in the C runtime and checked the grouped proof imports.

Interface review at `4c09628f535ea90935012512457d56fd009f3fae`: Reviewed declared code families, placement of fresh aggregate results, independent source replay, and bound C++ calls with changing arguments.

Interface review at `a99bd17d51b1a83eaee3a2e1c1cbe0f79f617b1f`: Reviewed direct allocation into the fresh tree and the ordered deletion and allocation obligations for map and set clear.

Interface review at `9cfd692ef736ea0d05fda693a90dde1c476def72`: Reviewed deferred C++ range conversion. Fixed loans are described at bind time. Watched operands still compare their address and extent before dispatch.

Interface review at `d66a02e422e7dd47f353ed24dcef26b16d66e73c`: Reviewed VC-005 and the native and Reference loan paths. A scalar slice lends its visible interval to a shared view during a call. Both exits release the loan. The slice cannot lend edits or let the view escape.

Interface review at `081c84fbe95ada6e0598f5170545e4eb3a371667`: Reviewed VC-013 and call effects. Bound byte tables retain every checked descriptor. Ordinary entries reuse checked endpoints. Wide effect masks preserve the same set of writes.

Interface review at `76932136af1809e96f363a704c6e49bdf00aac6f`: Reviewed VC-004, VC-007 and VC-013. Range expansion preserves explicit operands and supplies the declared middle fields in order. Each field still requires its usual type and transfer checks. Native readers keep constant result widths in their range checks.

Interface review at `4436a634c8e2ea8a22f7bc4a4b77903af9b8af10`: Reviewed VC-013 across variable-size loans and fixed-size outputs, edited records and stored handles. Both native entry forms check every nested view against every writable range.

Interface review at `58232f6b7ce6ea51a213b29e3f30abc251accdf0`: Reviewed VC-013 for native calls with nested byte rows and variable-size writes. Empty rows cover no bytes. Every nonempty row, including a final unpaired row, is still checked against each write before entry.

Interface review at `2d8326e3bc06d1c319104226b4b0862d01bbad20`: Reviewed VC-005 and VC-013. Indexed edits name their private adapters by handler and storage type. This preserves linkage across unrelated edits, the two exit masks and the host ABI.

Interface review at `65e91c9345e1f62a64577980ffab022db51fe4ce`: Reviewed the proofs for VC-005 indexed edits. Every generated adapter is tied to a source instruction, the resolved handler and the collection it edits. The diagnostics and typing proofs use the same evidence.

Interface review at `5ca67f8e672f57f735502c6964eab7e04b3e9bd9`: Reviewed VC-013 and VC-017 for retained stores in inline calls, shared disposer identity, placement of private workers and comparisons between fixed-size arguments.

Interface review at `a37a906baced4eec7b3cb42b84fb185558153ed9`: Reviewed VC-013 and VC-017 for retained stores in inline calls, shared disposer identity, placement of private workers and fixed-size argument checks. Calls with dynamic extents retain their shared endpoints.

Interface review at `2b62be390e1e064bda39f1236b70d0432863b2c3`: Reviewed VC-005, VC-012, VC-013 and VC-017 for typed buffer loans, nested resident edits, native method modes, owner bindings and shared results on both ordinary exits and faults.

Interface review at `6bbec682ae7b95e7b30caf89d279b0d7b92e7180`: Reviewed VC-005, VC-013 and VC-017 for shared inline projections, synchronous store edits, nested faults and package disposer identity.

Interface review at `e5643c091a9a5fda0b7d0ce0fcf86195a38e1fc0`: Reviewed VC-013 and VC-017 for header layouts of nested stores, typed element access and distinct worker compilation settings.

Interface review at `759c7b1a47986359f4afee6fa15deb414758fcce`: Reviewed VC-012 and VC-017 for imported code rows, their declaration scopes and source locations, and generated workers in separate compilation units.

Interface review at `d2581eed1ec7e9eecc5f09b7ef38cc3b4da25eba`: Reviewed VC-005 for call-scoped product and array loans, generic element inference, native extent specialization and both exits.

Interface review at `dad52bff3f966b8017f7710993f313d57eb6e663`: Reviewed VC-013 host method lists, the descriptor layout and the archived and loaded table client

Interface review at `080e5a6de9ee9a3e1b981e391dcf32bbee6b32fb`: Reviewed record field enumeration and ordered template arguments, source and archive visibility, integer widening and the corresponding source readers and proof clients.

Interface review at `9c7f2664ac7b754223eeedcee3fc815d3fad3775`: Reviewed indexed field projection, the C++ local entry selector, split headers, concrete span adapters and the unchanged external pointer ABI.

Interface review at `f91f2f558bf7bf7ee070b8c8f013980797324bc5`: Reviewed signed long constants in preprocessing conditions, C++14 and C++17 header selection, and the unchanged scalar literal grammar.

Interface review at `adc12111b5eee9268b965853cc9e2e1d9ed0aece`: Reviewed source admission and per-checkout snapshots of package plans. Neither the language rules nor the generated ABI changes.

Interface review at `ecf73eec7d8e12ce5875f0aef3ddfa5ea9b16f6b`: Reviewed field bindings, ordinary vacancy and refusal cleanup, the independent reader, and source and archive clients of shared templates.

Interface review at `1dc4d34be84bc60d2c6091e9437a5c499ced853a`: Reviewed bound frame dispatch, handle checks and fault retirement, and the proof that sparse replanning preserves worker bindings. Public declarations and the archive ABI are unchanged.

Interface review at `bace27e36173f15f4c0692815bb5e413d94712c1`: Reviewed grouped Surface inputs, recursive numeric initialization, their independent reading and concrete C++ handle adapters against VC-001, VC-013 and VC-017.

Interface review at `144d1ad5cf7d9deed5f08e22cea4d3f8d751b29a`: Checked the location and ending of each expanded mode group and retained the ordinary argument grammar.

Interface review at `75968e14760374afebdf91eb9d3c1b9e8c59cc22`: Reviewed private record disposal, defining-module grants, provider signatures and drop through ordinary and recursive storage. Added the generic state_store operation with a retained item on refusal.

Interface review at `088777e9497f47419a03c7652cc48b1f484233e6`: Reviewed dense buffer custody, typed C++ handles, private variant layout in inline getters, BorrowCase projections and return of the original shared address.

Interface review at `6b570e4b44cc172336ff75135104792d57c9fd2f`: Reviewed case ordinals, source visibility, constant dimensions, ownership, native layout and the corresponding reference semantics.

Interface review at `f5b4ff23518a53cabcfa28d699de209bf258ccca`: Reviewed the scalar lane semantics and tag projection and included the shared dimension and case readers.

Interface review at `3686fb2b58473ffc7bbc483bdb92ed0ac51d71f0`: Reviewed derived input groups, inferred places, indexed ownership transfers, saved stacks and host snapshots with the conditional move and reentrant queue clients.

Interface review at `b3e6a6b7a9204d085dcf838e0048ad62b1e28bdc`: Both the checker and native export reject the unchanged discard fixture because the resident must remain live. Its assertion now names the resident and distinguishes the refusal contract of other inputs.

Interface review at `1f544b2354e4acfc4afc48d1a22f39d2443270d8`: Reviewed grouped arms, independent named-case coverage and recursive forwarding through occupied slots, buffers and arrays. The nested write tests exercise both bounds and preservation of noncopyable residents.

Interface review at `089fd012a849cd6474bcdac0bbf5b7b209bbbefb`: Reviewed the independent reading of nested resident paths, remaining worker arguments and exhaustive match arms. Sparse stores retain worker safety without an assignment correspondence claim.

Interface review at `524c2d4798c3d834e0e20550e0909cdc3be1a6dc`: Reviewed checked integer conversions, zero constructors, ordered copy tails and fault cleanup of lent residents. Reviewed the vector additions, package cache scope and corresponding native and proof checks. Source rules and native layouts are unchanged.

Interface review at `d1d55829022eedd14c2338bde79ab5364eff7ec1`: Reviewed typed zero construction in the object renderer. Moves still transfer the original slot, including its banks. The object and transfer proofs use the same renderer as the worker.

Interface review at `88e5d95c5f3de046850300b8fbecb5db7294339c`: Reviewed private scalar reconstruction and the ordered final writes visible to a caller. The checked view renderer retains its original source and destination expressions.

Interface review at `b2f54fdc6dfac27c0b2ccdc293cfb32714cd486e`: Reviewed enclosing-scope expansion, owner cleanup and checked occupancy during a record edit. A local reused after packing retains separate storage.

Interface review at `53aa69c599f0fe74830702810f77f41b6920ccb2`: Reviewed independent record coalescing for each edited input under VC-005 and VC-006. Each accepted input closes with its original, disjoint ordered fields. Caller-visible behavior, the ABI and the edition are unchanged.

Interface review at `e31b4e2a76236a66d14721b7433b93afc3810a0f`: Reviewed direct indexed edits on forgettable array elements under VC-006. Preflight preserves inputs, either ordinary exit restores the item and an abrupt fault unwinds the callback. A byte-backed mutable view retains its snapshot semantics.

Interface review at `75d17fa79e7e99076db9383fc16cc339d6fc216a`: Reviewed typed slice arguments in foreign workers. Header and linked callbacks receive the same borrowed pointer and extent in C and C++. No ABI or contract change.

Interface review at `36f8683b8b9edb1fbdc4b1c57a91ecaf1ca279fb`: Reviewed the reserved-slot insertion helper on successful, occupied and out-of-range outcomes with a host-owned pin.

Interface review at `ab5af521774419c2d82679d25d58c88330b47f05`: Reviewed read-only receiver results, handle binding at the final package link, native and archived clients, and independent row ownership.

Interface review at `6252b9edf74dcb4892c20ee18dead62d7eb40c89`: Reviewed final-link selection of archived providers, shared state placement, grant and retention proofs, and native layout for returned loans.

Interface review at `385a2c9d2cb6f342344c3f3da6d0ee116ca3d688`: Reviewed typed zero initializers, their independent lowering, call-scoped view descriptors and native transfer certificates

Interface review at `4d420454665fb39a9753a281b16f06aaa1e386bf`: Reviewed VC-005, VC-012 and VC-013 for shared loans of interface descriptors, native table declarations, scoped calls and package placement.

Interface review at `d7d995b3c9c41bd296b144050cce44bf840c883e`: Reviewed the direct calling convention for shared source workers. Archived calls, mutable places and the two ordinary exits retain their existing contract.

Interface review at `dafdd3b9cd34cc598ac5850618c753afb63bbc7b`: Reviewed collection traversal, independent source replay, callback argument types and the unchanged public C interface.

Interface review at `6a324c80ff35c81dba7fce751b3bebd482971719`: Reviewed integer requirements, array loans, field comparisons, constant receiver bindings and their source and typing rules.

Interface review at `0b80915c127d79ccdb5d82a4e3e0bd2542534bcd`: Reviewed admission and lowering for named and projected loans, release on either exit, the shared row traversal and C++ export names.

Interface review at `8330ad4a680af8b4ea1ede1d48c98ab3f852a09a`: Reviewed native entry checks for overlapping loans. Each fixed-size input or result retains its known width in a mixed call. Lifetime, refusal and ABI rules are unchanged.

Interface review at `4953c41e3d52f94369a1325426a8291e4af23048`: Reviewed lexical input expansion in composed signatures and both call outcomes. The Core interface still receives individual checked places.

Interface review at `1c3b5ccf20b94bb894cd175c93a4736df660a193`: Reviewed S-FRAME-001 and VC-004 indexed call continuations and VC-013 inline declarations of granted foreign providers

Interface review at `22f7537f19809d6c402fcf444d36f4c342c889cc`: Reviewed VC-013 buffer loans, typed C provider includes, VC-017 inline worker placement and the shared BF16 rounding step.

Interface review at `881b55e621f64c0a3c0e627f102ec8c93bfc568c`: Reviewed S-FRAME-003 label scopes and masks, VC-011 library operations, and VC-013 and VC-017 host range checks and provider placement

Interface review at `1a44405ce7c04569b589f0fe8054d14f937f9bd3`: Reviewed VC-013 scoped host inputs, callback dispatch, retained range lifetimes and reader separation

Interface review at `a8101d6550a4bbccf63f30c4babb2c28b24a69ac`: Reviewed VC-013 scoped host inputs, ranges, and the cancellation theorem for all loan positions

Interface review at `e1744406a96fed2080506eebfb2a9adc1782e362`: Reviewed S-FRAME-001, VC-004 and VC-013 scoped disposal, host release order, provider headers and standard library clients

Interface review at `1c34dd0bfc865ea32231b70845b9e96199ae212a`: Reviewed S-FRAME-001, VC-004 and VC-013 scoped disposal, provider declarations, failure continuations and scalar import planning

Interface review at `e325a2053912c664c92d0ca3eaafaa8b71e36af6`: Reviewed S-FRAME-001 and VC-004 body lifetimes and refusal at named, indexed and nested taking calls

Interface review at `119ca6d65fa3880ff0c4982550a2f445f830f09c`: Reviewed VC-013 and VC-017 for C++ buffer loans, shared call indexes and derived worker identity

Interface review at `049774acf00c7c92af5a817647bb9d7e1bdfeb39`: Reviewed VC-004, VC-012 and VC-013 for taking host methods, both exit masks, disposer sharing and C and C++ declarations

Interface review at `3d7ef6bec90c549d43bf391ee3881256de346654`: Reviewed VC-013 host lifetimes and receiver loans, constructor cleanup, method input projection, and conditional deque mobility against the paired guides and native clients

Interface review at `8393388808075b669aa8a55e2a2e522944759832`: Reviewed VC-005 with the task library and shared references on both branches of a native query

Interface review at `0a15d2890480335ddac36fe304cf39ef6457e13d`: Reviewed conditional BinaryHeap mobility under VC-007 and VC-013 with a host-created priority queue

Interface review at `671eacdc37c522c3809df0dd6e594c4f91725dea`: Reviewed VC-010 and VC-013 provider suffixes, physical bindings, package identities, exit publication and host grants

Interface review at `0b70be43977930c50b19fb311a944312803c653b`: Reviewed VC-010 and VC-013 direct provider frames, scalar representations, pointer hints and native return conventions

Interface review at `b00f7d4bf53b3b2894b6292cbed64949752d7239`: Reviewed VC-012 owner edits, VC-013 synchronous callback views, package fault effects and signed strided layouts

Interface review at `dbe6412792c9b1d3d3af0b2af74551ad65b56ed2`: Reviewed VC-004 and VC-005 nested resident edits, VC-013 mutable C callback inputs, inline method layouts and common extent bounds across local calls

Interface review at `b96f4cfce190976255982b1ae14b2b83c16c8d5a`: Reviewed substituted inline layouts, custody on both host exits, shared decimal lexing and contextual constant rounding

Interface review at `ffbb06f3fadf456f4fcb7709a8406adf0080e859`: Reviewed host result custody, staged cleanup, C++ transfers and shared execution for a sole local bound worker

Interface review at `4aad7275544001c95379178d45ee8fb55936cb0a`: Reviewed C++ method result types derived from checked slots, host FP policy and bound entry reconstruction.

Interface review at `1ba984f16196a4c5b3ed408060abfd4d5b6a71bc`: Reviewed native allocation declarations, grants, physical reload and exclusive loans through in-place partitions.

Interface review at `0ea808562988d99ee93a23cf9cb0347900b6b7f4`: Reviewed native allocation declarations, grants, physical reload and exclusive loans through in-place partitions.

Interface review at `74c17c5ed4a10fd342cba9e2b9d8a53605952040`: Reviewed native allocation declarations, grants, physical reload and exclusive loans through in-place partitions.

Interface review at `451d46c0ad0c398bc0ba864197867740fcfad92c`: Reviewed native allocation declarations, grants, physical reload and exclusive loans through in-place partitions.

Interface review at `29848c626ca68dcf9ba0ed06c206746a235bb432`: Reviewed shared allocation loans, descriptor layout queries, predicate destinations, inline buffer loans, short byte copies and strict floating-point controls across worker boundaries.

Interface review at `7ee1b7b6dddfd8d59de19b17d0ae750ad03f91a5`: Reviewed C++ method selection and synchronous refusal, cache snapshots, nominal dependencies and the ordered native plan transport.

Interface review at `c878e501b5b5f850b411efb195854210b6013df7`: Reviewed lexical field bindings and traversal, checked byte views, whole-type requirements and native layout propagation.

Interface review at `b36ec44dec150c5b59b8ea470c1c4999640d0d8d`: Reviewed native callback table storage, lexical field origins, generic byte loans and the supporting library and compiler modules.

Interface review at `f853b29f46a7201051755ff735eabaf586499a78`: Reviewed native build reuse and the include search directory of borrowed C providers.

Interface review at `0c661c461c2bead810d3e075bbe71b8344f1d4a0`: Reviewed VC-013 local ownership across host callbacks, borrowed return, replacement and the exclusive edit guard.

Interface review at `65dc3de4f8de3b9b4848d51efd78ba96ca8e4ba6`: Reviewed VC-007 packed octet access and VC-013 typed receiver loans, including short reads, a second store, reentry and refusal.

Interface review at `7c2baacf595ceb4a0a91c53a311a8bb122e2fb1a`: Reviewed packed fields on resident octets, loan selection, evaluation order and the corresponding parser proofs.

Interface review at `298a56670b8cc4c72929cb6ca04d5fe53764588a`: Reviewed subdirectory selection for standard modules and the consumer with a module-specific assembly grant.

Interface review at `ed0877007c5465f05fab2d061b2e888e6b336582`: Reviewed AArch64 feature selection, archive round trips, native module use and the assembly grammar.

Interface review at `64995d2f4faf5262533c7b9b54857e00918e39d7`: Reviewed the local owner update, reserved vector push and both outcome fixtures.

Interface review at `80072505f6d4c800d699bdb27504688c612ccc34`: Reviewed lazy traversal, checked insertion imports, native count results and AArch64 compiler feature names.

Interface review at `a0b673e30b30ca0c987155ab60079077989f4642`: Reviewed immutable package data, byte-view binding, initializer evaluation, native declarations and archive reuse.

Interface review at `b235f89d0d9dcdd6588caafd7ad625b91ffb09ae`: Review native owner transfers, status reporting, template dependency changes and the package examples

Interface review at `f5e218e7ea0894b682a4a4a370b18dd4f48c38fe`: Review checked read-only projections, host bindings and worker placement

Interface review at `a189125b0c47332a3ef9cab725b0f5c4d7b946c2`: Review private C++ owner transfers and vacant storage without changing either exit or ABI

Interface review at `0c1d0b9de5036d4c9eeade6880ed8b57d3659356`: Review field-based cleanup of local variants and linked storage in inline entries

Interface review at `982728d858e1d48a24653365adc3cdb69beacc50`: Review scoped product and variant transfers, borrowed matches and native aggregate placement

Interface review at `8e134b4c52b9134e20eef03d4af0a63c2c331f23`: Review C++ typed result collection, callback forwarding and the reserved byte append


Interface review at `03e22d9de5b2a6491840e863a1ba1aaf8a3c49c5`: Review checked range reuse across rebinding and the unchanged invocation contract

Interface review at `75009769ca6690c22520ca95269948795d994a2c`: Review package-local inlining of eligible definitions and unchanged host interfaces

Interface review at `742244b11a776121987708f8abe43e41d665a83a`: Review inferred lexical tuple bindings and the live-prefix rule for checked vector writes

Interface review at `615c87da37e985d82a40ea4357f090fe3631a265`: Review direct construction of empty sparse stores with both occupancy layouts

Interface review at `5078d26b5f7341a53d7052699afd0c5d93e67d9a`: Review selected worker inlining at checked indexed edit sites

Interface review at `13c7493a8a86e5db861b46187735412a7fec4955`: Review typed function addresses, borrowed arguments and returned end pointers

Interface review at `797b2d6963538943f6a0c5d0a024f915a78adc8a`: Review editable typed regions and explicit modes in whole-frame calls

Interface review at `b280233a9f75a2e8a479c19f96123fcf2ba5d4fc`: Allow indexed cell loans and retaining edits, and specify the transfer of a single live allocation between a cell and a buffer

Interface review at `1d3da231c3138e2514b882aff56ab0343ce1a757`: Keep worker requests local to a named entry without changing the owner checks, separate calls or public ABI

Interface review at `0a189bc760f174a39c2797c6b7223f3bdeb7cb18`: VC-013 lends plain native slices under the assembly grant and preserves the VC-007 initialized prefix when batching buffer transfers

Interface review at `c849a752a62d9ae7c1589660bfe664e438f84800`: VC-013 allows a C++ host to implement several interface methods with bound worker fields while preserving each logical input and loan

Interface review at `c58f90ef361078dad4382b874482620b71daf7a2`: Reviewed returned windows, call separation, unchanged position anchors and fresh multiple-result bindings.

Interface review at `88f10d7315814d05ad97d250644ee63b314b81d2`: Reviewed composable mutable byte splits, bounds on both projected arguments and nested typed loans.

Interface review at `8effd3d515837bf3e4d7e383e4c5443cdc438f9e`: Reviewed allocation origins through retained edits and owning fields, typed host results and native source attribution.

Interface review at `2420ce67887e934d0e7da1afb79e5b664e87a05b`: Reviewed native loan publication and source selection for shared host entries.

Interface review at `be01dc0b6360c43af601f9d23fc477923f69e60d`: Reviewed input-only forwarding, agreement with the source reader and fresh public results of C++ status entries.

Interface review at `86d1620fdbf6ea970aad29b1da29f5528f881aee`: Reviewed optional code families in logical bodies and explicit interpolation in templates, including nested selectors, source locations and archived clients.

Interface review at `e3680c3a09fb739db61223d78e3fe97f4af682f6`: Reviewed VC-013 function metadata, inline and grouped host declarations, cache reuse after edits and dynamic binding. The ordinary C calling convention and host obligations are unchanged.

Interface review at `aa816cd092970bb51921c4fad5eaa609a2a3a389`: Reviewed S-FRAME-002 input storage, result and owner lifetimes, S-FRAME-003 discarded columns, package admission and the search and map clients.

Interface review at `6ceb1ab6b6973591fc37b8714916d8cf9891496c`: Review file and procedure code names, static substitution, and the unchanged member values at the Core boundary

Interface review at `17945788a60708342fccdbd6d953d63baf1ca861`: Review product declarations, typed headers and code tables, whole views, and statement block placement.

Interface review at `38103cf27b4e4c28aa5beb72eedf4adf833941e7`: Preserve instruction labels and file settings across physical procedures and lookup expansion.

Interface review at `35cc447477b020b842e01092290933d2fd1dd388`: Review grouped imports, lexical argument and result ranges, integer comparisons, masks and interval traversal under draft 449.

Interface review at `28798756996c6f4d8cef8e1bd3b639710c18bd8c`: Review grouped imports, lexical argument and result ranges, integer comparisons, masks and interval traversal under draft 449.

Interface review at `a6aa0086f166f1bb7dd66b4b41cd414d82482a4c`: Review local type bindings, borrowed inputs, hygienic expansion, literals, typed limits and assembly under draft 450.

Interface review at `1729d4fbe70d630fb487a1ba4b08e7cc3da72d5b`: Review local type bindings, borrowed inputs, hygienic expansion, literals, typed limits and assembly under draft 450.

Interface review at `a9e1d70f1a7119e586040b025e166fcbd21ac4f2`: Cover borrowed inputs, hygienic expansion, scoped types, assembly, typed bounds and retained literal sites in draft 450.

Interface review at `e93232cff5b51afe690df0db0ec6e0b4ee1ecee4`: Review receiver modes, ordered writes, short branches, grouped code tables, host declarations and paired reads in draft 451.

Interface review at `45e9bc6a03a7762065a4649923fd76f302830831`: Review shared declarations, nested receiver and member-write origins, bit-preserving packed fields, code-family enumeration, and the fitted loop prefix.

Interface review at `9d66ca5f44ae22b790443e3cd8bca5204fe28e50`: Review native call isolation and use of standard package imports in the interop tests.

Interface review at `6de3fc22840c2880806df324686ce218f7348d8e`: Reviewed loan modes, literal endpoints, counted views, family imports, slot restoration and native provider contracts.

Interface review at `2e8a4db0dfbca3aa0f7b20a015ea903d8c179fea`: Reviewed checked field conversions, dimension scope, and typed numeric table declarations, imports and reader proofs.

Interface review at `b20abc69f1166eb88a5de44d2450ca1a3a7490db`: Reviewed the equivalent register lists and ascending native byte lookup blocks on AArch64.

Interface review at `8dd38a32fce434a7af755a188b0e193e6b152d09`: Review projected tuple reads, member masks, shared caller specialization and equivalent checks on scalar permissions and SSA substitution.

Interface review at `8852d62f78629ca7370201e1eee5f79599768e94`: Review grouped declarations, typed scalar selectors, checked destination writes, edit feedback and the revised library algorithms.

Interface review at `071e05a3ceaa78f869e9947397a392ac697e7a49`: Review grouped header openings, static ordinals and literal table workers

Interface review at `551afcb7e30932ecb998eac72af560009d710a90`: Review expected record construction, integer representation and mixed links

Interface review at `a43d2685b9c4e24053c31a22620676437e3efd47`: Review lexical code selection, typed loans, packed transfers and integer rounding

Interface review at `4703ef764278a9f926c0a7ca06e170afa6c443b8`: Review fragment argument composition, saturation precision and descending interval proofs

Interface review at `a7d8e2495439e4009bdd0ec6e387bb233f7e8632`: Select explicit conversion instances and preserve the modeled module exports

Interface review at `bda0fcc9aef77252d19404fc8708ff00f89798a9`: Review domain inclusion and bit-preserving implicit promotion

Interface review at `7277e00dcc87a9e6afcf9768231d1f351ff45e7b`: Review typed explicit conversions, the integer value theorem and the tuple-based library definitions.

Interface review at `93f9fa3c3534e28e8cb29674043e8c4243114cce`: Review the typed consumers of successful calls and unannotated field groups in logical structs.

Interface review at `bf9f930933689a92e2f13a93d827815429ccbf0e`: Review the shared integer classification, source edit suggestions and lexical membership lookup.

Interface review at `f61ec27e639d0480aa0c77e0c20bb96a7750e25a`: Review typed construction, pure host worker imports, indexed occupancy, named lookup certification, and the signed magnitude routine.

Interface review at `3c73725063e4061c49f746fbdc134558ce2ad86c`: Review the portable scan over adjacent encoded integers, its scalar continuation and its reconstruction proofs.

Interface review at `639f5bf74c50880fcd14c62f3654dae2356f59fc`: Review the new shared-window lowering, the bounded scan analysis and the typed reader proofs.

Interface review at `3b218462bad958bda6395814bc309949d7d93007`: Review the shared reader ABI, package domain dependencies and nested mobile borrows.

Interface review at `1d16166c100677ee043a3c86d2b7c62d37c43af2`: Review the flat template operands, checked delimiters and package disposer inventory.

Interface review at `ab10304a0d715ebce2d40d192aefacff0153f965`: Review typed selections from a nested record in logical expressions, call operands and loan origins.

Interface review at `03e01620b1cdbc8ccc91c433a90d1ca19f7e006c`: Review the physical record grammar, fresh lexical dependencies, edit replay, and the portable packed-lane functions.

Interface review at `fe95eb47acd3815374195ecbedd5120abe0ff348`: Review the shared package admission and source replacement procedures.

Interface review at `52b8081e291e01b0c07959e98976328737112cb3`: Review the read budget for code vocabularies and the proofs of replaying captured package sources.

Interface review at `a211c15a745c70988d6d32b35070af6270286529`: Review admitted comparisons, indexed field selection and file-local nominal families.

Interface review at `658e8444994bb7908379a4c8e3e1b28f7c1d090c`: Review the typed scope in editor symbol lookup and the declaration boundary for selected fields.

Interface review at `3e70e32c8bdb6c5d238e5e4d0d191196bbfeb320`: Review host range admission, record selections, Philox and the bound on unsigned integer input conversions.

Interface review at `96dd5aea33243ecc8f0cda70e5c9a720658049b6`: Review typed-window comparison, the shared operand loan and the exact host count limit.

Interface review at `d9879a5355887e35036f7602239c266e82b8e422`: Review plain constant sets, the declared file names and the updated borrower rule reference.

Interface review at `cf748dd906b84683838d693298232af2425a42aa`: Review the resolved file environment returned by package loading.

Interface review at `b81f3b086b3d6f61a87dca977d06896e072c969b`: Review generic typed equality, receiver calls, compact result groups and the shared SplitMix64 source.

Interface review at `0ba2075aec2cfdba1a9af914f9b582cd5d082149`: Review typed host ranges and equality, package name resolution and imported wrapper calls

Interface review at `1498529f89ad22afe1efd467b18200f798c1858f`: Review byte range and literal comparisons and the equality guard in the library

Interface review at `245a5a10550a1f124a6e2e3240016400f38cfda8`: Review propagation of bounds across total unsigned transfers

Interface review at `592d7e77ef133e3a78322a7d52d5da5392d03327`: Review receiver implementation selection on incremental package checks and the shared value type

Interface review at `c1a0e790c284dc031da02f0ef2b5b3458076f096`: Review byte equality, strided table lookup and compact code declarations

Interface review at `9f0190d0fd05fa3c617e0f7db3691ede99432c38`: Review direct signatures, linked literal certificates and checked import reuse

Interface review at `167b0e7b4040b3b3e9758b29590f3f38b92ab59a`: Review word occupancy, checked window origins and bit-field packing

Interface review at `25ccd1362ada75a996285676646b311405d8a445`: Review typed declarations, bundled standard imports and verified frame joins

Interface review at `7041b202cb73b6053406de95cc01aeeebeb04331`: Review call and constructor expansion, scalar path prices and flag packing

Interface review at `6439d95281b35263592746eada6ce4185c816567`: Review installed signatures and contiguous table translation

Interface review at `223e2f09ecf436215c9b21f827ff6ba9877307a9`: Review computed store values, imported helpers and native owner descriptions.

Interface review at `7d90637550ac4b32ce2170e226eee7ddbdf671c1`: Review the row preflight, loop lookup and portable and native transpose contracts.

Interface review at `7b7873fc5d29cf29e9a4185bcddac09df62d1b78`: Review integer conditions, indexed receivers, operand names and the installed inspection command.

Interface review at `0c2a0be55e734c1fde4dcf52eee9a66a5ebb14a0`: Review the cost of literal contexts, effect and type queries and the import of scalar comparisons.

Interface review at `f37b9cea986c71f70afbc1fa2d13291ea3a0b8e4`: Review literal inputs, indexed argument origins, packed columns and BF16 input flushing

Interface review at `33bdff3beab014237fe320a625597bf7424bb991`: Review ordinary code families generated by declaration loops

Interface review at `40102f26ea39907d73b6b6d655c92ad66f32913f`: Review call suggestions for indexed operands and repeated scalar literals

Interface review at `11af8c572a21a8bbe8adbaf32f7371be8c30bb23`: Review the table extent and view separation used at lane entry for VC-005.

Interface review at `ed45c87228e02c89bd83ef5fbe7ef2681dc6e4d9`: Review the typed exits under VC-012 and the scoped address bounds used in the direct loop under VC-005.

Interface review at `aae103aa29cc625a9a251c215b6f451feda5b55a`: Review fresh lexical openings in VC-012 and ordinary access certificates in VC-005.

Interface review at `9abfa786c2a24445c9e919bbc2087f2c0f22203c`: Scope the VC-005 arithmetic proof to nonwrapping spans and keep a checked tail when grouping table reads.

Interface review at `93cdc1fe310d80adbcf73ecaf0f5e278ed0df158`: Review the VC-014 item binding and VC-012 tuple editing with the grid and single-row contracts.

Interface review at `19ea9f095708606552f9304d4ffda7b4a942c6aa`: Review expression body edits and scalar helper placement by distinct callers

Interface review at `fd6a422a9c20184a20ae4e4c45a979135ff41f86`: Review the shared resolver for frame and logical call overrides

Interface review at `6e0cf1896ab5d523b5b3ead0e072677eac6e49ec`: Review code family prefixes, static word comparisons and independent word streams

Interface review at `92a871f8df476d94e496ca5c5463ac785843d778`: Review typed signatures and retained operands for private assembly leaves

Interface review at `df1cc7aa8b351edbad592c88ce6620a350fe1fe2`: Review the typed assembly grammar, shared cursor bounds and byte capacity proof

Interface review at `a634d26330328dfe6ecd29b817b631e8b57bb16d`: Align single destination reads and negated operation tests in the paired readers

Interface review at `0320500632cea129d37266d7cee9fe0e7dd102cc`: Align typed headers, static scalar lists, match arms and indexed call exits

Interface review at `e7c5591a00d7a6145ce91272c9febfb2e0d84168`: Review space-separated conditional calls, floating operations and contained integer loads

Interface review at `6e3418ddb6805d82176e7a64a893ee10644542bc`: Review the scalar row grammar and native widths of bit fields

Interface review at `e5c934adc22e100ee5dbe76fd2027365e4305b91`: Review the checked BF16 layouts and exact bounds on lane addition

Interface review at `92bc063f4cfe66121070604a68dc4d5aef1f0fde`: Review static indexes, spelling lookup, repeated worker arguments and access evidence

Interface review at `0eb6e8a08b05689022dc01c2816fdd1cc25aa8ed`: Review typed packed fields, shared header edits and proofs of worker operands, emitted instructions and frame planning.

Interface review at `b42fa0a2485e38936cedd23f555f68f4af69a613`: Review shared carrier names, repeated packed views, static stride queries and BF16 half selection.

Interface review at `2b394476a3d8702fc933ca0facc2c99c46a7286f`: Review shared byte permissions, anchored positions, paired windows and typed table and frame access.

Interface review at `02afc3ed2abd5171818a1324d3adde8ac108090d`: Review checked ordinal products, shared C declarations and the native packed transpose.

Interface review at `0406de824055cf2d8915f0ce01d80094d4c1971d`: Review uniform static tables, cell indexing and linked value dispatch.

Interface review at `b1cba029a3c182417959bbea5d1644b3fcb6eb1c`: Review single results, aligned window expansion, linked call eligibility and scalar trials.

Interface review at `9f39b411e917f501a749d4a785bd68f7ce494521`: Review signature substitution, matching offset proofs and compound writes through windows.

Interface review at `d099d57451342f0b8c6d303cbbd6920f88186af2`: Review proof of each validated lane, packed source correspondence, and unnamed outcomes.

Interface review at `7ff81fb90e7a24e83b7ce686dc1c853bca1a2acb`: Review complete and independently bounded traversals in the emitter and reader and typed store permissions.

Interface review at `6cdd72eb6a5c278833a98a3986a39f56e1e44c0a`: Check whole fields in the BF16 conversion laws and parse unreachable mapped blocks.

Interface review at `2b829e9afd2c28e5b216222bb5c0d1f945bffe7f`: Review comparison-bound word propagation, grouped search and three-way byte permutations.

Interface review at `04fac39f8551dc225ce250b032c32e52b3945b63`: Review full-width map stores and searches in both byte orders.

Interface review at `009bffa5dfa8455abe23a225ed8b720c33f1ec2c`: Review the effects of composing calls, indexed names and incremental rendering.

Interface review at `dc79ec47c81c9850285c7f133b353bdb612b34b4`: Review positional argument groups and the independent header reader.

Interface review at `1fe28933a019366f7dde7728df9c1c4e060d69c1`: Review the numeric selector rule on fixed-width values and call results.

Interface review at `d847b3de19332e02d49d6dff07c3f7e4d64abecb`: Check positional indices, selected edits and width-dependent library expressions.

Interface review at `44df3a55a82e831f3f5530369b5615f8ab40b2c0`: Review lexical arithmetic, dense borrows and conditional inputs in checked loops.

Interface review at `8ef9ed7d0d2063d1da45d460f1e2852e70311e5f`: Review single and windowed Philox, scoped place edits, grouped argument scanning and dense length evidence.

Interface review at `688fc2fcc078a3c39eee9456fb06d6925318bf70`: Review scoped refusal cleanup, captured collection edits and literal replacements on integer map edges.

Interface review at `844bb5ece6bb5231b74b5e046506cf7ca92f9cb7`: Review the independent scoped owner reader, captured edits and the last wide result of a store.

Interface review at `dbf928668e6abeaad356167120ce24f2555298f8`: Review direct call result selections, scoped initializers and their standard library uses.

Interface review at `00ccadc3ba911d877ef980997c4b98a72449aba5`: Review numeric masks, grouped results, signatures, indexed restoration and integer lane output

Interface review at `92b06f8944c0996cdbb5e32a009bfd40be361d4b`: Review numeric casts and ambient extrema with the lexical reader and both sort key directions

Interface review at `f342cd545af00e7a157bb9b66be43bdb138fc2e8`: Review integer domains, typed calls, packed windows and worker dataflow

Interface review at `627a38f09fd1725e589b3852942b8c62c8b8cc59`: Review fragment inputs, byte predicates and branch and loop bounds

Interface review at `8d1cbee3c676c35ce52f4386c8aad7e40790c93b`: Review call loans, numeric conditionals, packed windows and loop results

Interface review at `ac84a34e360fc4d1ac13dcb2ce17b7041599c74e`: Review named byte layouts, octet equality, indexed exits and assigning traversals

Interface review at `0866efe3116228f0234af546de259193550a57a0`: Review ordered control flow, clipped byte updates, editor fields and snapshot traversal

Interface review at `825873b5626e3cda7e768b7c9befcb10c00fd8b5`: Review projected loans, typed stores and scalar and native row conversions

Interface review at `b379b5a4e7056b2882b004aefdcc2830fde80245`: Review typed store separation, low-word arithmetic in maps and compact float layouts

Interface review at `7942a9bef26ee485f2486ac3ad010c233f2ed0ac`: Review optional input preflights, conditional views and access coverage

Interface review at `f025804980149017799ad3b7bbe087c7d80b8aca`: Preserve external entry inputs and results during call and lane analysis

Interface review at `0cfc3026694114099e5761df85055ce6a752bac9`: Review open entry membership and high-bit observations at the host boundary

Interface review at `1d9890b8cc10ede7f8aad01015acde336b44c98b`: Review matching strides across views and use of folded masks

Interface review at `831a13d8c04441fa1fa821f596133f866f4a84fa`: Review decoded byte prefixes and the signed ambient conversion proof

Interface review at `34dc384c7452cdd0c24b0f519e9987f840dfb9ed`: Review grouped input ranges, nested views and local call assumptions

Interface review at `eb4e4b4deeba5dc484beec2df3ee19f7f1ff3a46`: Review terminal expressions, empty products, logical call help and protection of native floating operations

Interface review at `516c83da6c9353cf1eff6e21d15917e1475fcd44`: Review shared editable inputs and the call boundary used to lower public and linked workers

Interface review at `000e48a8989eb35d4e0f6728bcbed4d7a249c6af`: Review half-open packed loans, folded bitwise reductions and local word arguments across calls

Interface review at `36383f5ff4722d742031b2331dd20b86c70e5d1c`: Review literal tables, inline alternatives, and lifetime evidence for window endpoints

Interface review at `236d2840c338491d5abf13e93ade7f3288f4d2eb`: Review code catalogs and source declarations shared through module, package and static expansion

Interface review at `6d2523bfc1207155962ec3a3a46e6e3eaa53219c`: Review computed names and typed window origins, with shared inequality evidence

Interface review at `e94465a6b097d4e55dce95a6b4c987fdc1f88f1c`: Review opaque field projections, positional calls and the fitted read prefix

Interface review at `77452c5688608d4a5bff120c5079d756737577f8`: Review persistent word bounds and explicit construction of fields without zero defaults

Interface review at `16c0f205624309a9a130e2e37ab2b390268b0521`: Review equivalent exclusive end guards and residual work after specializing calls

Interface review at `189c3aeb7c996ead6786f12f84a18342196cb4b0`: Review imported field permissions and the scope of windows on an indexed element

Interface review at `95ce17c952756a2d24f5abe730eda2cdb9b24040`: Review signed numeric rows, zero-valued word results, and read time for positional places

Interface review at `0296c0cfbbff2e01c7a664b2eaf6fb073c6a91c8`: Review composition of imported row tables and all directional iterator declarations

Interface review at `dbcd82388a528468ec5245c8ffcc4fc3a9e61fda`: Review optional SDK packages, signed strides and complete local call contexts

Interface review at `b98181181ebcf1f78d7c02260bf04b7c0dd55918`: Review signed comparison domains and propagated operand widths at loop entry

Interface review at `df0eaa65cfb565da27e5980e371622462d338907`: Review specialization of distinct groups after a shared trial and conversion of signed selections

Interface review at `cf492360ad3eead3f5c3dc1aab1f78c09c64d270`: Review widths for comparison operands and the selected value

Interface review at `b3f8aa460396de4e7364724be214636c6e890310`: Review header outputs, code defaults, shared inputs, word bounds and byte reductions

Interface review at `4178f8fe5a05bd18bd93033b6bbe67ba5cc8bcd3`: Review the scope proof, native cursor results, nested word widths, promoted rows and optional slot data

Interface review at `b668ee374536cd8ca65104e55bbb839f3edfc1a3`: Review word condition lifetimes and foreign return publication

Interface review at `b6a4db4398b5b6b2d08907f2e09403ca9946edd2`: Review typed view folds and both foreign-adapter exits against the independent routing theorem.

Interface review at `0f0f841dcb085ab1540710507c2e31c4878add0a`: Review static collection scope and the independent nested selection derivation. Check byte loans from retained Python objects.

Interface review at `7298c6361f088045c56d48d919c7a9e9284d5233`: Review the defaulted positional suffix on both source readers and the fixed-width byte transpose across complete and partial cells.

Interface review at `9fdf33aaea87758864af854aca3590c651ecf871`: Unify iterator ownership, allow partial open-domain statements, trace quiet payloads of selected streams and compare shared word bounds.

Interface review at `ec53b12795204a1fd379c726c24eb777635b66ec`: Accept private procedure names at existing header sites, share vacant Python owners, and fit strided loops to each input view.

Interface review at `e10ef8951c6ee06eca5253c0280fbf407c8c7e07`: Use the resolved scalar type for aliases and input defaults, share byte transpose tiles, and keep consuming iteration separate from direction tables.

Interface review at `e722760484bc12e62a36d06f6a3881e107f75865`: Share dynamic interface declarations, index checked headers and reuse feasible word and ordered mask facts.

Interface review at `9bd161e2387a24e424e057ecb4feed569dc9f26e`: An independent reader validates packed literal results, continuations and empty keys. A method with an inline receiver ends at its contract boundary.

Interface review at `3f22c9ff0f30e8bb1cc39d58ab1b669c8e024d2e`: Use one code table for scalar and packed conversions. Bound dense matches, preserve scalar reads between rows and record the full Reference frame for carried exchanges.

Interface review at `e48aebb7cf0776c9f804595d282d82864092e2de`: Check both literal range forms and the actual copy limit. Share borrowed word iteration, native storage operands and bounded imports across fixed views.

Interface review at `9f7244c68d3a078030125d687d4898a7eec46bac`: Local tuple publication preserves record types. A complete row supplies every declared code column.

Interface review at `89f5b9dd7837acb9950a86780204c6d1fd66c811`: For independent output addresses the native entry checks each extent before comparing them. The lookup provider shares its short-row kernel.

Interface review at `4468134cd0b2ecb9d9bf75ba57ff49b3964deddb`: The C entry groups fixed result validations only when there are no input regions. Byte translation and transposition share row definitions.

Interface review at `cec75c5999b429e34d59bad109f4ace37f35905a`: A full row map can carry the choice between an independent input and the destination into its dependence check.

Interface review at `f02740feaef2f0400b184790b927d879638913fb`: For packed literal lookups the emitter keeps all reachable source arms. Matching returns may share a checked C exit.

Interface review at `56461f6e4e2b6d1d1189fad1dc18e9276dee205a`: Integer interval membership admits inclusive upper endpoints and signed operands. Check the original operand order and signed comparisons.

Interface review at `ad20fe0171d075e084ef04a587049550aad7dff5`: Typed Python byte views expose their owner by read-only projection and transfer. Families can select declarations from nested static grids using their bound rows and the visible caller tables. Checked expansions restore the arithmetic mode and record definition and call sites separately. Reuse expansion for float and integer conversions and little-endian cell dispatch. Move vector contraction to the module that owns its storage.

Interface review at `21867af33e8ab6626a0e27d0140e83eacb364873`: A static binding checks an unsigned word in the current expansion. The reader preserves the complete sibling suffix, selected values, independent source origins and explicit wrapping operators.

Interface review at `9c7b417f64c53b75c91a8cec2887e492977ed2b7`: A static condition uses the checked static word evaluator. Shared table widths govern missing keys and widened defaults. A deque preserves its circular index and restores owned slots through the same scoped operations. A Python binding can reuse the declared names of a code family.

Interface review at `37ffff3f388ee6a3218f16110e1e04cc0210e13a`: Early constant expressions reuse the existing scalar member rules. The two conversion providers read precision from the type. The map and packed key traversals preserve signatures, digest order and owner custody.

Interface review at `f34730ab33bd1904290c8a490ac3c32a636da39e`: Preserve the checks, slot releases and ordering of owned vectors, heaps and structural comparison. Compare each compiled interface using the libraries shipped with it.

Interface review at `8b085d262a4fb03d3ef6d0d1550ff64c0d71287c`: A short total expression can observe the length of an incoming view at the cost of one scalar operation. Recheck an edit between a payload read and a length query.

Interface review at `c098887e7f3df2f5aa6796a1945feec980ae33ff`: A worker records whether a fresh host needs no shared disposer. Replanning may retain that host across changes to frame forwarding. VC-017 applies independently of the shape of the new body.

Interface review at `ebb557548ed229a02e941dc39e5e89f591b8c092`: Ordered floating operations observe the call-site environment in scalar and grouped code. Scalar replacement tracks local fixed array cells through both exits and backedges. Occupancy and source PC accounting use the same rewrite.

Interface review at `ac2d5dd51bad1986ddebc320bf045fa707bc5659`: Nested whole-frame calls to fixed local implementations use a shared admission pass. The propagated_quiet lemma connects every discharged edge to the resolved call predicate.

Interface review at `507c409e94b668c09f6b0eaff2b60b768d7205f6`: Ordered literal instruction expansion retains exact column origins. Checked calls can initialize matching fresh outputs directly. The package planner costs multiple scalar returns along their longest path.

Interface review at `55d4b48efd81f44eedcf7147c1cef271c411947c`: Review forwarded template operands, word and owner ordering and scalar leaf imports

Interface review at `00a537264a0c0733666ccf86d1cbb4397455fa01`: Review single-scan template binding, typed result models, and observable arithmetic

Interface review at `af3ea1dead8a3c37f5e673f97b0a2617ec16b193`: Review scalar trap publication and specialization of retained lane inputs

Interface review at `11adc198bd8bc98fefb97f4dc7d25ae2ba91ff30`: Review scalar argument and result transfers, indexed selectors, and arithmetic table reads

Interface review at `fb3c607b1dd59acd7add789dd469937409c11316`: Review namespace re-exports, staged assembly and typed row conversions

Interface review at `cbbc3a37ca5eb54bcb5ae99d34a55fc146e9e40f`: Review ByteIndex ownership, cell borrow effects, carried exchanges

Interface review at `dcbb25a1a3a76d5f17e44d0ca48877c58475e32a`: Review named integer results, inline tuples, assembly selections, ordered byte keys and short transfers

Interface review at `188fa84408622315f49ebf10c17b1e25eb5a6690`: Review signature boundaries, ordered comparisons, word argument costs

Interface review at `59f1e8f21644bc4dc883cd79e9031295164303e2`: Review fixed-array construction, implicit loans, floating effects and matrix traversal

Interface review at `1b6e989a833a58646563c4844846520a46d9d0f9`: Review the floating group and remainder, deterministic F16 and BF16 traversal

Interface review at `14d772df9b663ebd8655868c5c00a72744f6c662`: Review the package test for edited generic imports and the native example linker

Interface review at `6441d7b4ca10a8052ae4bc98f806b57e75bcc237`: Review the shared worker after the automatic import of total scalar bodies

Interface review at `5abcab43629eaab4245dec059f145b0ea02324af`: Preserve floating effects and choose native operand locations

Interface review at `f014b3630bc713e192a00f4a48597ce0293620d1`: Resolve literal domains and preserve effects during lowering

Interface review at `f4174cd47141fffc6f279f68b4f22fe3fe813c4a`: Review ordered results, module grants and ordered stream folds

Interface review at `7c0f85a5933afe0975b44c6790f7ff460b65e0ee`: Maintain private layout visibility during inspection and archive loading

Interface review at `3b11776a71bf7367fed751a6a92a8accfaae72a4`: Review static alternatives, ordered results and layout visibility

Interface review at `f1c3f8d234424c4c2ea58eb2163dc992f3e129fe`: Admit by-value products at direct C calls and evaluate pure branches within a lap

Interface review at `184b6499ea1e9f287e21c6253e6437b014f12a59`: Resolve named code attributes and propagate mandatory call guarantees through local helpers

Interface review at `9967653f6d9d59646ecce7dafc4bfdbf4fc020b1`: Check common ownership at native object boundaries and prove uniform lane tests from unsigned conversions

Interface review at `b940e7306d8d8a779dd053dddcddd51872e54a09`: Read finite columns for tuple assignments and short-circuit predicates and repeat typed masks in the standard library

Interface review at `04cc745856bdb53f3f72cb3e00eb9eaca955fb95`: Check paired scalar placement, finite short-circuit predicates and portable object assertions.

Interface review at `cf343b14adba9bce4dc3d6363669ecf5f157427f`: Share private operations with importing siblings, retain token positions, and plan native objects and borrows per use.

Interface review at `62d87296982bc8ba135b59e3d7d55009057fd758`: Preserve sibling call sites in the source reader, retain authored token extents, and infer typed integer extrema.

Interface review at `10e328fccbd6a813edb91e6d47433446401c11e7`: Distinguish typed local assignment from a field initializer that can refuse a value outside its range.

Interface review at `7b801d226704c5c591de716c22a651737b5fd4c2`: Check a borrowed callback against its generated worker signature and exercise explicit saved-word transfers.

Interface review at `7fef11d2cfa23af026a5158d0587a289189b4024`: Reviewed static selection and layout-dependent specialization, indexed loans and updates, numeric host calls, mixed range guards and reusable collection traversal for VC-001 through VC-006, VC-011 through VC-015 and VC-019.

Interface review at `47c6eb255a9b17a3dc4c186a859ba8fa89988e96`: Review typed inputs, indexed fields, collection algorithms, host results and bounds for grouped execution.

Interface review at `453855a4cdeeefcdc1e1eafa8f588788e173260b`: Review the new typed collections, header and loop modules, and the independent private allocation test.

Interface review at `ce2828137862bf0d4087028db0eb1dd4e5e499e9`: Check each declared byte order after family expansion and each map transition after the scalar capacity call.

Interface review at `85c98c1404c78209ed0c65bb24358574e4d4eab3`: Review argument order, named field loans, nested storage, provider controls and scalar worker placement

Interface review at `8254923138ebbd4f04b33ec63c947fa27fd1f643`: Expose resident map edits through the storage module and reuse checked instance bounds in package proofs

Interface review at `93916e26bca9b42842653fe6c9ff2dc1646cf721`: Review typed inputs and computed tables, child field selection, guarded templates, traversal over several collections, indexed loans and native callback contexts with the shared collection and numeric operations in both readers.

Interface review at `3a462bb7f07c36ba427945071996e4165382e150`: Keep the full trailing zero count for scalar word parameters and reuse a narrow binary producer through SSA copies.

Interface review at `9df5a82887787fbddb909a1f6682f4663a2ce14c`: Review the input and result policies of ordered binary32 sums, the synchronous one-source callback and packed reads of complete records.

Interface review at `3c277cb59e106a10f43cc26d914f4ddcc1ddcb32`: Review filtered traversals, structural record comparisons, nested assembly templates and the borrowed bitmap and slice APIs. The new rules lower to existing Core operations. Shared workers, loop bounds, table storage and interleaved loads preserve checked refusal and arithmetic effects.

Interface review at `8626f5173bbab8e0aa41ee1b356f56a84ea59e3e`: Review the complete framed traversal, bitmap and slice sources. Check the shared declaration proofs and exercise a nonzero substitution in the nested assembly example.

Interface review at `ef8dcd9f73d68845e9a8475ee7c0704e2b4ac2e7`: Review grouped record fields, static table projections, named bits, public templates, widening, immutable native rows and their reuse, and ordered stream schedules.

Interface review at `72496301c8949d3b6e611abbeb79e6bb6c22b46e`: Review VC-014 and VC-016 tile pricing for copies with dynamic dimensions. Reuse the fitted row estimate inside a tile.

Interface review at `e7c17c2f6ea9d48dc6ca1e69b43893dd7f7abe04`: Reviewed shared signatures and local loans, argument order, update statements, return and failure bindings, integer coordinates, byte labels, prefix writes, strided reductions and bitmap operations against the Core frames, refusal paths and native exports.

Interface review at `3edd9e848b9e3faded5a65b74f8b7ce3b1e3b8d1`: Reviewed repeated tuple forwarding and explicit assignments on both exits, and how the loop report names file and worker boundaries.

Interface review at `2a863b4cedb2b8ffa57cf996244c458221f858f7`: Reviewed local type names, record defaults, ordered rules, sibling edits, both call exits and their proofs. Reviewed indexed lookups, worker placement, byte runs and fills, signed conversions and independent column and word reductions. Existing native signatures and storage layouts are unchanged. Four exact C provider names are newly reserved.

Interface review at `664b7c1325d9f482792e572848a4be467ab083dc`: Reviewed local type names, record defaults, ordered rules, sibling edits, both call exits and their proofs. Reviewed indexed lookups, worker placement, byte runs and fills, signed conversions and independent column and word reductions. Existing native signatures and storage layouts are unchanged. Four exact C provider names are newly reserved.

Interface review at `14cb857877414dd04e65d04fb072f2fca6a11d2c`: Reviewed guarded writes, nonzero selection, type-directed buffer loans, multiline expressions, family imports, and exact ratios. Reviewed sparse and dense growth, typed exits, call observations, counted transfers, packed field and signed conversion laws, and indexed package planning. The two profiles keep their native signatures and storage layouts.

Interface review at `eaa4357e97fb9c51473092cc9cf444bb55693531`: Review family defaults, native member names, provider tables, shared row and heap operations, and arithmetic and storage proofs for the selected rendering policy.

Interface review at `cd68e65bf47f2a505222514618c422e83b014cc8`: Reviewed draft 474 source resolution and table dependencies, assembly operands, result reuse, typed numeric views, ordering, and the checked lane rules.

Interface review at `f39d22b8431ebb6f0fc94c26a07910a12e579931`: Reviewed returned loans, template selection, scalar sets, checked memory traversals and native host interfaces.

Interface review at `1301db22da3d89c3a49c4519a7f422c4494802f3`: Reviewed draft 475 signed set examples and numeric template scope. The binary64 ceiling and truncation keep their proved formulas.

Interface review at `3f8ae8726766a8c49c324d2faa4f9be366079510`: Reviewed draft 476 source scope, receiver calls, empty values, match continuations, type queries, checked transfers, stable merge, native precision and their paired examples.

Interface review at `1766e25cacafa07d78caa461439536ad5bcf1fb8`: Reviewed draft 477 indexed places, fixed constructors, byte tables and loan endings, generic exits, native result placement, direct successors, checked loop arithmetic and retained library proofs.

Interface review at `1c889e765c3937ca84d92685775873051a474f23`: Reviewed the interval proof for deciding a branch from both operand bounds.

Interface review at `34a2506c73b4e925ef86d2defebfe9f1ee52e988`: Reviewed typed results, shared projections and lender rules, native entry names, fixed queries, strided maps and prefix scans, numerical and collection workers, and source and execution proofs.

Interface review at `fe3d6d00590d7669e54fd3fc739b923b6825308f`: Reviewed the arithmetic proofs and the generated C coverage boundary for narrow and biased prefix scans.

Interface review at `1cccff78b3848abf3ccaf17d1cd4c5f4c654786b`: Preserved the certified IEEE number extrema and the comparison keys used by public C exports.

Interface review at `3e741e1cdcbcc00c91ae84a44d0d105d252f24f4`: Reviewed public input groups, fragment scope, tuple results, column defaults, owner edits, packed byte offsets and native loop refinements against the paired rules for custody, evaluation order and both call outcomes.

Interface review at `b3051ec3725b3442d8b28483523276ba0de77acc`: Reviewed the scratch registers used by the Arm binary32 rounding rows. Both operations preserve their existing API and floating-point contract. Recompile clients of std/native/f32_integral_rows.vive on AArch64.

Interface review at `d5d0af8f416baf8fd529016b87a6fc7fb6cc6441`: Review scoped expansions, grouped columns, empty variants, register roles, floating conversions, package placement and shared library operations

Interface review at `dea71099219d37965e78081b56abc9d91497dc45`: Verify the placement count and selected table headers against the revised source reader

Interface review at `f75307c5bfef05d415c5257571f2c4fe6ff14fdb`: Review direct literal tables, guarded integer conversion facts, static row widths and CPython module registration

Interface review at `8cf4b16b1752a40753a4089bfab32fe2473e85bb`: Include optional resident storage and CPython registration, subclass initialization and callback ordering in the reviewed interfaces

Interface review at `bec660dd63eab73241ca52dc2caed2e715b832d4`: Retain nominal disposers through field edits, preserve each native class initializer and cover catalog row fragments in the grammar.

Interface review at `4462bceddba0325cdfaf432e9e4bccda046c5c2d`: Lend writable typed views to direct providers, expose cached C entries, and build Python extensions from checked catalog rows.

Interface review at `f5e91636fcbdcda0e574d59289a09fd601a5d128`: Select positional call operands and projected byte cells from visible rows, and bind CPython arguments and results by type.

Interface review at `bfde831635c00372a035f7fe7cfa2da14c5ae852`: Keep matched keyword owners live and admit signed BF16 narrowing on supported Arm hosts.

Interface review at `8acf2cc78552c3f2a22375b51028ac8177a18170`: Bind private native disposers and callback addresses, preserve both exits and terminal cleanup of scoped edits, and transfer typed values to Python owners.

Interface review at `35f98ac4bc5125ef2d93a3f3f0836393b74a1d4d`: Review scoped callback control inheritance, protected worker linkage and native output member selection.

Interface review at `5ef81422a0b99f201e65841b0b1501ea57970eea`: Review worker summaries for effect-free branches, cached host entries and published pin addresses.

Interface review at `c02c278a7d359fcbc47a66bde723c6f4dbe1ac76`: Review region producer signatures and grants, direct initialization, and ownership across Python iteration and callback failures.

Interface review at `c461f3557781ba7defe90433d287c3fbc68a4ec1`: Reviewed VC-001 and VC-013. Each default-control callback owns its provider context. Implicit cleanup establishes required controls and restores its caller on both exits. Python owners can opt into explicit host release.

Interface review at `12a8eded5c82c8b29c2bb36e27339444db4ee3b5`: Reviewed VC-001, VC-007, VC-009 and VC-013. Disposal effects follow owned type arguments and worker calls. Saved scopes retain accrued flags. Native entries defer cancellation through threaded disposal.

Interface review at `c5a555af1fc07a9c177a09f238bf620364a42eec`: Reviewed VC-009 and VC-013. Native link plans include implicit releases when protecting enclosing control scopes. Ordinary cleanup keeps its effect-free exit path.
