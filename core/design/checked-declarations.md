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

```sh
./dev coverage core/std/owned_deque.vive deque_front
./dev coverage core/examples/service.vive main
./dev coverage core/std/tests/sync/results.vive outcomes
./dev coverage examples/durable-kv/wire wire.request
./dev coverage examples/durable-kv/journal acknowledge
./dev coverage examples/durable-kv/service workers
./dev coverage core/std/tasks.vive --typing
```

For a file, omit the procedure to report its public declarations. In a
package, use the public member name or an unambiguous private name.
A named query can also inspect a private procedure or an imported body.
`graph` distinguishes a concrete specialization from an abstract declaration.
`bodies` identifies the reachable procedures. A declaration with open
dispatch can acquire other dependencies when specialized.

Each export separates compiler admission (`checked`) from the actual
certificates in `proofs`. A successful certificate includes the theorem
names, claims and assumptions. Otherwise `firstUnsupported` identifies
the first boundary or instruction the certifier refused, including the
callee and source site when available.

- `typing` certifies the [explicit Core judgment](explicit-typing.md).
  Use `--typing` in place of the entry name to check the whole set of
  declarations once, including open generic bodies. The per-entry query
  checks the selected instance. Both forms accept a package directory.
- `sourceContract` connects a framed Surface signature to the explicit Core
  typing rules. Every return reachable in that graph meets the authored
  occupancy and loan obligations. This can succeed for a server that uses
  foreign calls even when there is no Reference execution proof.
- `sourceEvaluation` checks the lowered operations against the retained
  Surface definition. `sourceOwnership` checks the authored frame on both
  returns. `selectedLink` compares typed calls and instructions with the
  admitted declarations and method bindings. A bodyless import cannot
  certify its implementation. [Translation checks](../Vive/Compiler/Correspondence.lean)
- `progress` is reported for a `deadlock_free` entry. It distinguishes
  a [proof about the projected interactions](../std/sync.md#check-for-deadlock)
  from a check that a provider promises no blocking effects.
- `destinationWorker` certifies a worker and its reservation helper.
  Use `./dev coverage core/std/tasks.vive task_lane` to see the conditions
  for recovering each published item exactly once.
- `scheduler` covers the projected machine for any finite schedule. A
  closed `main` can also earn the service receipt and settlement theorem.
  Uninitialized locals that no reachable instruction uses do not affect
  the projection.
- `interleaving` lists each parallel dispatch in the reachable graph
  and the PCs for its five outcomes. The [Reference proof](../Vive/Core/Reference/Interleaving/Transfers.lean)
  starts at the dispatch. At any finite schedule prefix, every captured
  owner or loan has one holder, including when a worker unpacks a
  single-field resource. Immutable references can read scalar fields.
  A reference borrowed from a slice points to a resident of the original
  input. Aliased readers can share a target. Writers can
  share a backing region if their byte ranges are disjoint. The join
  preserves borrowed arguments and places both sets of outputs according
  to the workers' exits. Launch refusal leaves the caller and memory intact.
  The proof assumes well-formed, backed inputs and exclusive writable
  ranges. It accepts loops and nested ordinary calls using the certified
  [primitive rules](../Vive/Core/Reference/Interleaving/Primitive.lean).
  The worker's inventory includes every suspended caller frame. Nested
  dispatch, recursive and projected worker calls, protocol grants and
  owner disposal are outside this certificate. It does not establish termination,
  native address identity or C thread safety. Replay the examples in
  `core/` with `lake env lean examples/check-interleaving.lean`.
- `dispatchEntry` checks the [path from the export to its first fork](../Vive/Core/Reference/Interleaving/Entry.lean).
  From well-typed entry arguments and valid byte permissions, the actual
  scheduler either refuses during setup or establishes the worker proof's
  input conditions itself. This covers construction of the two jobs in `outcomes`,
  local shared references in `sum_point` and the call to `read_pair`
  in `sum_byte`. It also covers [`paint_split`](../bench/concurrency/joined-bytes/fill.vive),
  which passes two windows of one mutable input to `paint_halves`.
  The [window proof](../Vive/Core/Reference/Interleaving/Windows.lean)
  connects Core's separation rule to the actual prepared descriptors,
  including empty ranges and bounds refusal. The caller path must be
  straight-line through the first dispatch, with any early refusal
  returning directly. Later dispatches need their own input conditions.
- `scheduledReturn` follows the [actual Reference scheduler](../Vive/Core/Reference/Interleaving/History.lean)
  through the caller's continuation and ordinary return. At every active
  prefix the caller or its current helper meets the flow checker's
  occupancy facts. Either exit satisfies the caller's slot and reference
  contract, vacates required locals and restores the incoming byte and
  word-span descriptors and retained root slices. The [built-in scheduler](../Vive/Core/Reference/Interleaving/Execute.lean)
  follows one of the schedules covered by the proof. Nested joins such as
  [`spawn_twice`](../bench/concurrency/owned-channel/scalar-spawn.vive)
  can earn this certificate independently of the worker-memory proof. It uses the actual
  order of memory operations and needs no serial execution assumption.
  Scheduler-specific grants, allocation overrides and total forks are
  outside the projection. Ordinary return is a premise for the exit
  guarantee. A nested join earning this certificate still needs separate
  evidence of its workers' permissions and memory safety.
- `workerSafety` and `isolation` check the concrete call graph. For a
  permitted entry, `Checked.callPolicy_closed` proves that every callee is
  permitted and that no reached body has a local violation. A refusal names
  the responsible body and, for an instruction, its PC. The proof relies
  on the compiler's call edges and effect rules and any imported promises.
- `referenceFrame` covers definite slot occupancy and exact-root reference
  values on ordinary returns. It tracks byte descriptors through projected
  calls, including preflight refusal and restoration of the parent views.
  It does not prove termination, fault handling, native pointer identity
  or general memory safety.
- `dequeRead` appears when the checked instructions and their callees match
  the proven indexed or front read. It covers the exact resident and unchanged
  Reference memory under the stated ring and fuel assumptions.

`nativeTrust` lists native leaves, external storage and unresolved dispatch.
These reports do not grant provider access or prove native equivalence.
Both commands are available as `lake exe vive inspect` and
`lake exe vive coverage` from `core/`. Exit 0 means the query produced JSON.
Read each trial and proof status separately.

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
