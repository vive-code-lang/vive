# Checked library declarations

Use declarations when a frontend needs admission facts without generating native code. Consume the checked reply rather than reconstructing occupancy or loan origins from source text. Package clients should use the published package interface described in [packages.md](packages.md).

The query uses the compiler’s loader, checker and name resolver. Any source error in the linked program prevents interface emission.

## Query a file

From `core/`, use the named executable for repeated queries.

```sh
lake -q exe declarations examples/resource/cursor.vive
lake -q exe declarations --within ../surface/tests/resources/pair.vive
```

For a single query from an empty build cache, the interpreted driver needs only the declaration module.

```sh
lake build Vive.Core.Declarations
lake env lean --run tools/declarations.lean examples/resource/cursor.vive
```

The command writes the library's public interface as one JSON object to stdout and exits 0. A parser or checker rejection exits 65 with its diagnostic on stderr. File or import I/O errors exit 1, and invalid command usage exits 2. A build failure, a crash or any other exit leaves the declaration query unavailable. Callers can use the query's exit status without interpreting diagnostic text.

Pass `--within FILE` to query the names that code inside that file can use, including its local private declarations. Lean callers can import `Vive.Core.Declarations` and use `fromFile path` or `withinFile path`. For loaded source text, `ofSource sources` returns the parser or checker result. For parsed sources, `ofProgram program` checks the external interface and `ofProgram program (some origin)` checks the view from that module.

## Inspect a call

From the repository root, try two alternatives at a [deque read](../bench/sequence-reads/deque_reads.vive).

```sh
./dev inspect core/bench/sequence-reads/deque_reads.vive deque_reads_run line:20 \
  --try 'call deque_front<owner> view last else broken' \
  --try 'call deque_pop_front<owner> q item else broken'
```

The live `first` reference comes from `view`, which borrows the owner `q`.
Another read can bind `last`. A pop would mutate `q`, so the checker points
to the binding of `view` and asks the caller to finish using it.

The JSON reply includes the authored `source` line and all its lowered `sites`,
including generated cleanup. Use a zero-based PC from `vive ssa` instead of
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
- `call` maps formals to actuals, exit occupancy and origins. A failed
  window preflight keeps the input frame. `mayFault`, `workerSafe` and
  `isolated` include callees. Null means the effect depends on a type or
  implementation still to be selected. `byteBankWrites` lists zero-based
  formals requiring separate saved-word stacks. For an open declaration the
  list includes potential writes by implementations the caller could select.
  A `sharedBank` obligation names the target, type arguments and zero-based
  `position` whose stack the selected implementation must leave untouched.

Each `--try` replaces the whole authored line in memory, preserves indentation,
and checks the captured program independently. `trials` lists admitted calls
or the first compiler diagnostic for each proposal. A line can also express
a primitive without a call. Trials leave disk unchanged and do not execute
code. The [language server](../../editors/vive/README.md) also accepts trials
against unsaved sources and a project's selected implementations.

## Check proof coverage

From the repository root, start with the inventory, then ask about one entry.

```sh
./dev coverage examples/durable-kv/service --entries
./dev coverage examples/durable-kv/service service.main
./dev coverage core/std/tasks.vive --typing
./dev coverage core/std --recursive --typing --report /tmp/vive-types.jsonl
./dev coverage core/std/tests/sync/results.vive outcomes --waits
./dev check formal
```

For a file, the default is the public declarations. For a package, it
is the compact inventory. `--entries` checks each locally defined
concrete body, including private helpers, under its own specialization.
`--typing` checks the declaration graph once, including open generics.
A named query accepts a module member or an unambiguous procedure name.
It lists the selected `bodies`, including imported workers.

For a directory, `--recursive` visits tracked `.vive` files as independent
inputs. It aggregates entry results by default. `--typing` requests one
declaration result per file. `--report PATH` saves one JSON line per
file, including failures. Rejection fixtures and files that need a
package context can be unavailable. Check the project separately.

For a standalone Surface client with a provider, specify
`--core-library PROVIDER` after the entry name, `--entries` or
`--typing`. Use a project query for packaged imports.
[Provider queries](../../surface/design/inference-proof.md) give examples.

To inspect an opaque owner with a known native layout, append
`--host-types METADATA` to a file query. Use the same text file as
`nativeOwn`. Each line supplies the declaration name, absolute path
of its module, Rust type, byte size, alignment and destructor symbol.
The query binds this authority only at that origin. It does not execute
or verify the destructor.

**A zero exit code means the query ran.** Read each status. `proved`
means the indicated theorem applies under the listed input assumptions.
`conditional` means the claim depends on additional obligations, such as
a provider returning the declared payload. `unsupported` identifies
the first boundary the proof reader could not justify. An instruction
diagnostic includes the procedure, PC and source location when available.
Ordinary compiler admission is reported separately in `checked`.

### What does the source mean?

| Query field | Question answered |
| --- | --- |
| `typing` | Do the recorded occupancy, loans, permissions, obligations and grants agree with an independent, terminating [Core type checker](explicit-typing.md)? |
| `sourceTyping`, `sourceContract` | Do the [resolved value annotations](../../surface/design/inference-proof.md) or the framed signature agree with the checked types and exits? |
| `sourceEvaluation`, `sourceOwnership` | Does this entry preserve expression order and checked arithmetic? Who owns the outputs on each return? |
| `selectedLink` | Do the selected procedures, layouts, library functions and method bindings agree with the admitted instances? |
| `sourceProgram` | Do the retained definitions and linked Core agree on completed calls, faults, memory and provider state through the whole reachable graph? |
| `sourceSafety` | Do the [execution guarantees](../Vive/Compiler/Correspondence/Safety.lean) carry over to the authored procedure? |

The [qualification report](../../benchmarks/results/2026-12-02-formal/README.md) counts the results for local entries, package members and clients with an explicit Core provider.

The [source proof](../Vive/Compiler/Correspondence/Whole.lean) starts
after lexical expansion and name resolution. A mixed program has one
meaning for each selected worker. The report counts retained Surface
bodies, Core procedures, generated bodies and provider declarations.
Both executions use the same external replies. An opaque declaration
supplies a contract. Its code remains outside this proof.

### What survives execution?

| Query field | What to inspect |
| --- | --- |
| `referenceFrame` | Live and suspended slots, nested storage, exact loan roots, and release records through calls and faults. |
| `scheduledOwnership`, `hostedExecution` | Ownership and storage in all workers and their parked callers after any successful finite sequence of scheduler steps. A hosted run includes resources held outside the task tree. |
| `byteAuthority` | Backing of original storage and confinement of writes to the mutable entry ranges, including typed views. A serial proof can also cover explicit faults. |
| `workerSeparation` | At most one active worker can write an original byte. Disjoint sibling windows are protected, starting with exclusive entry grants. |
| `hostedFrame`, `providerABI` | Required output shapes, callbacks and input preservation at provider calls. |
| `destinationOwnership`, `destinationWorker` | Ownership while results are pending and the single-use reservation protocol. Check the stated prerequisites for each arena and ticket. |
| `workerSafety`, `isolation` | Whether each selected callee satisfies its [effect policy](../std/sync.md). A refusal names the callee responsible. |
| `progress`, `projectedProgress` | Whether any reachable state can consist entirely of disabled waits and unfinished joins. [Opt in](../std/sync.md#check-for-deadlock) with `deadlock_free`, or inspect a concrete entry using `--waits`. Unknown waits can prevent certification. |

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
  outcomes at each site. `scheduledReturn` tracks caller obligations
  through the join. These individual readers can decline a program
  covered by the more general ownership proof.
- `scheduler` covers the [common protocol machine](../Vive/Language.lean)
  and its library laws. `dequeRead` proves which element an admitted
  indexed or front read returns, including refusal.
- The [journal proof](../tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement)
  uses the replies to a particular invocation. Acknowledgement requires
  writes covering the original packet followed by sync on the same file.

### What does the native plan preserve?

`nativeTransfers` checks the actual call operands, window preflight,
alias handling, both exits and symbolic cleanup. `nativeBounds` reports
[validated access sites](loop-optimizer.md#when-a-check-can-disappear)
by origin, including those that retain a check. `scheduledBounds`
checks the transformed graph at live workers, even when the right worker
runs first. Open the named result for any additional `providerFacts`.

`nativeTrust` lists external bindings, host types and open dispatch.
Native layout, C rendering, other optimizations, Clang, providers and
the OS remain trusted. A proof of an emitted access or transfer does
not establish whole-program equivalence to machine code.

## Read the JSON interface

A source containing named byte layouts also reports `byteLayouts` in declaration order. Each entry gives `name`, the declared `sizeBytes`, and its ordered `fields`. Each field gives its `name`, `offsetBytes`, `widthBytes`, canonical `layout` spelling and `byteOrder` (`big`, `little`, or JSON `null` for one byte). For example, `bytefields Form 12 id:u32be@0 size:u32be@4 kind:u32be@8` declares three four-byte big-endian fields. A procedure can read the last one using `bytes.read kind view Form.kind ?`. Both file-query modes include these imported layout declarations. Lean callers with original source texts can use `ofSource`; `ofProgram` examines an already expanded program. Layout declarations describe byte positions and grant no pointer, authority or whole-view length guarantee.


The file query lists the entry module first and visits its imports depth first in source order. A shared or cyclically imported file appears once, at its first visit. Procedures and nominals each retain textual order within a module. Each procedure exposes its source name, type parameters and their key or ordering bounds, and its formals in declaration order. A formal has a resolved Core type, three occupancy bits (`entry`, `ok`, `err`), and the optional source formal of a returned loan (`loanFrom`). JSON types distinguish type parameters from nominal names and encode their type arguments recursively. Source aliases resolve to the types they denote.

Generic procedures publish the requirements inferred from their checked bodies and calls. For example, a helper that calls `ref.hash` on `ref<T>` reports `key(T)`. If a caller passes `ref<A>`, its row reports `key(A)`. The `keyParams` and `orderParams` lists include unconditional inferred and declared bounds in parameter order. A key also supplies ordering.

The optional `requirements` array lists type properties and method duties. A `binding` identifies a method and its type tuple. When a nominal receiver determines the implementation, the query substitutes that implementation’s duties through private forwarding calls. For example, the direct vector comparator reports the client’s `same_vector_dedup_items<P,T>` method.

A `selectedCall` names an application to check once the type arguments are known. An exact override can take precedence over a receiver or default body and remove the need for its fallback duties. If that choice is private, the public row names the enclosing public procedure. A `--within` query can identify the deciding method in its own module and gives an originating operation or call location for each duty. Generated slice workers report under the authored procedure’s name.

A visible static method has a `methodBindings` array. Each entry is a tuple of concrete types in parameter order. An empty array means this source declares the method without a concrete binding. The ordinary procedure implementing a binding keeps its own visibility. For example, `declarations bench/static-methods/order.vive` reports the two policy types accepted by `compare_by`, while their private `rank` procedures appear only inside their own modules.

A nominal's optional `anchor` gives the referent type of the shared view it requires. For example, `HostPosition` declares `HostRoot` as its anchor. On `host_position`, the output formal's `loanFrom` names `view`, the specific input that must remain live. Generic anchors retain their type parameters. The declaring module controls which fields callers may read. [Position declaration](../bench/scoped-records/host-boundary.vive)

A private anchored record can wrap a position tied to a specific field of its shared view. For example, `private record LeftPosition anchored Boxes via left inner:Position` requires `inner` to be scoped to the type of `Boxes.left`. To pack or unpack it, the module must project that same field directly from the exact view. A different field of the same type cannot substitute. The external query exposes the outer anchor. A query from inside the declaring module also reports `anchorField` as `left`. [Two-field example](../bench/scoped-records/projected.vive)

## Interpret exit occupancy

For the imported cursor library the resulting cursor formal has these values.

| Procedure | Entry | Ok | Err |
| --- | --- | --- | --- |
| `cursor_open` | vacant | live | vacant |
| `cursor_next` | live | live | live |
| `cursor_destroy` | live | vacant | vacant |
| `cursor_try_destroy` | live | vacant | live |

A frontend that selects cleanup on refusal must keep the owner in the last row. Retrying the third row would reuse a consumed handle. An exit mask describes what the caller gets **if that exit is taken**. A separate trapping path has no ordinary-exit mask. Error pairing, early-return cleanup and the choice of a finalizer belong to the frontend and library. [Cursor library](../examples/resource/cursor.vive) · [Paired cleanup control](../../surface/tests/resources/cleanup-policy.vive)

The importing client sees the nominal resource `Cursor` and cannot see or construct its stored handle. Private helpers stay in their defining module. A same-name local procedure takes precedence over an imported public one. Nominals expose their type parameters, resource/host-owned classification, whether the caller may pack or unpack them, and fields that the caller may read through a reference. A declared `read` field can be visible across a private representation.

## Host and conditional duties

An actual `host` declaration additionally reports `hostView: true`, including
an unused or empty declaration. Ordinary records, resources and opaque
host-owned records omit this optional property. It distinguishes borrowed host
schemas from shape-identical ordinary records without reconstructing procedure
uses. Missing metadata from an older tool is unknown; a new host connector must
require exact Boolean `true` from a supported checked query. The marker grants
no construction, lifetime, execution or field-access authority. Existing
`constructible`, field filtering and Core admission retain their meaning;
`constructible: true` on a public host schema does not permit packing or storing
a borrowed host value. Core currently rejects `private host` declarations;
ordinary private/resource field visibility remains unchanged.

`resource` records how the nominal type was declared. An ordinary record with `resource: false` can contain a live cursor and still require explicit cleanup. A checked drop requires an implicit disposer. An ordinary `err` follows its declared exit. A fault unwinds the live slots retained by the caller.

A `dispose` duty with an `ifFault` application applies only when that callee can fault. A generic that holds `T` across `forwarded<P>` can therefore accept a mandatory ticket with a non-faulting policy. Selecting the faulting policy requires a disposer for that same ticket. Core substitutes the application and the held type together at each call. A hidden condition is reported as a public `selectedCall` so the client can submit the enclosing application for concrete admission. [Expected public declarations](../bench/static-methods/conditional-duties.json)

Submit the complete lowered client to Core for admission. Executing a foreign leaf requires its declaring module’s host grant.

## Verify the interface

The Lean proof checks that the shared permissions preserve the checker's previous pack, unpack and field-read decisions for every module origin. The focused replay exercises the two cursor exits, combined-error payload occupancy, a generic returned loan, shadowed private procedures, readable fields and an invalid private body in an import.

```sh
lake env lean bench/declarations/Visibility.lean
python3 bench/declarations/check.py
```
