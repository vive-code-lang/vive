# Working on the Core optimizer

Use `./dev opt inspect` to explain a compiler decision, `./dev opt compare` to isolate a pass and `./dev probe` to check the resulting program. Run these commands from the repository root with the [pinned toolchain](../README.md#try-it). The driver builds the required tools and sends build diagnostics to stderr. To select a Lake executable, put `--lake /path/to/lake` immediately after `./dev`.

## Explain a missing bounds check

The [Opus header fixture](../tests/fixtures/media/opus.vive) reads the
channel count at byte offset 9. Two passes can prove the read safe.
Ask which one did so, then disable it to see the other proof.

```sh
./dev opt inspect core/tests/fixtures/media/opus.vive opus_head --at 'bytes.load channels'
./dev opt inspect core/tests/fixtures/media/opus.vive opus_head --at 'bytes.load channels' --without accesses
./dev opt compare core/tests/fixtures/media/opus.vive opus_head --without accesses --without difference-bounds --emit c
```

Look for `0 + 10 <= extent(header)`. The successful `bytes.window`
creates a view of `size` bytes. Access simplification traces the read
back to an earlier successful load at offset 18. Without that pass,
the difference solver uses the window and the test `size == 19`.
When the first pass succeeds, the solver need not build a separate
group for this site. Disable both passes to see the length check in C.
Ordinary compilation drops the trace after validation.

For a retained check, inspect the guaranteed gap on each incoming edge.
A null gap means the solver has no certified lower bound for that pair.
With `--json`, the report includes the required inequality, the producer
of the proof and the solver's certificate, edge and visit counts.
Projections that track the same words and extents and use the same
sequence of widening thresholds at loop backedges count once.

A plan can report several certificates with zero edges and visits.
[Abstract counterexamples](../Vive/Core/Difference/CertificateProof.lean)
can rule out every requested width before the solver propagates any
facts. The certificate count includes projections available for replay.
A narrower request or a detailed `--at` report can still solve them.
The solver checks every row of the incoming gap table before
[keeping only its changes](../Vive/Core/Difference/Compression.lean).
Looking up those changes recovers the exact row at each instruction.
Extra projections can increase memory use. See the
[compiler scaling study](../../benchmarks/results/2026-11-14-linear-compiler/README.md#evidence-limits).

## Inspect the inputs to a byte access

The [crossed windows](../tests/integration/checked_optimizer/frontier.vive)
example reads a four-byte field. The first branch selects eight bytes starting
at offset zero and leaves seven bytes from the index. The second selects five
bytes at offset eight and leaves one. The report pairs each window with its
own index at the read.

```sh
./dev opt inspect core/tests/integration/checked_optimizer/frontier.vive crossed --through frontier --at bytes.read --json
```

Each row identifies one incoming control-flow edge and its two operands.
The descriptor names the input or the instruction that opened the window.
Writing bytes preserves that identity. A loop can supply a different pair on
its backedge. Window preflight can refuse before the callee runs, so this
refusal has its own row. If the descriptor has several possible producers on
one edge, or its producer is unknown, that row reports a null descriptor.

`complete` means every edge has a named descriptor and index. The
`guaranteedGap` is the lower bound from the worker’s difference certificates.
It can be null when another pass already proved the access. `allFit` requires
a sufficient gap on every edge. `ordinaryProved` records the production
optimizer’s decision. The [original pilot](../../docs/research/math-corpus-coverage/experiments.md)
describes the earlier acyclic analysis.

## Build a batch before reading its prefix

The native worker can skip a repeated initializer on a private fixed array.
In this Surface example the producer can stop early, and the consumer reads
exactly the elements the producer wrote.

```vive
places: word
arithmetic wrapping
struct Item value tag

fn probe(n stop:word) =>
  let batch:Item[128] = ..0
  count = 0
  while count < n
    if count == stop break
    item := Item(count + n, count ^ stop)
    batch[count] = item
    count++
  sum = 0
  for item in batch over ..count
    sum += item.value + item.tag
  sum
```

For `probe(5, 2)` the loop writes two items and returns 16. For `probe(5, 0)`
it returns zero without touching the array. The optimizer follows each
`index < count` guard backwards. Setting `count` to zero establishes an
empty prefix. An increment extends it when every path to that increment
comes through the successful store at the previous count. The store must
immediately discard the displaced value. In the resulting C, the assignment
writes the new item directly and the original bounds checks still select
the success or refusal edge.

This requires forgettable storage with an unpadded layout and private homes
for the array, cursor and exchanged item. A hole, a read past the written
prefix, an escaping array or a retained old item preserves the fill. All
readers of the array share one backward traversal. The planner selects the
fill and the corresponding stores together. [Planner](../Vive/Core/Optimize/Initialization/Prefix.lean), [control-flow examples](../tests/unit/LoopInitializedPrefix.lean)

## Select a borrowed byte view

```vive
fn pick(left right:bytes, width which offset:word) -> byte:word
  let rows:bytes[] = [left[..width] right[..width]]
  row := rows[which]
  byte = row[offset]
```

Each window checks its length when it is created. The worker can keep
the two pointers and a single length because the count in both windows
is the same input. A whole fixed array has the count from its type,
even through a reference. Other constant sizes and branches whose
incoming windows agree also qualify. A fresh row from a directly
called worker qualifies if every successful return establishes the same
constant byte count. The planner uses the checked body in this unit and
takes no length from a refusal or a foreign declaration. The table index and byte
offset still have their ordinary bounds checks. If both indices fit their
respective bounds, the native compiler can remove the tests.

A table with unequal or unknown widths keeps each row's length. So does
a table passed to another worker, which receives the regular slice of
descriptors. Neither path copies the referenced bytes. The
[storage planner](../Vive/Core/Native/ByteTable.lean) only changes
private, locally indexed tables.

## Select a stage or worker

Use `--at` with a zero-based program counter (PC), `line:N`, a source location or an instruction fragment. As in [call inspection](../design/checked-declarations.md#inspect-a-call), `line:N` selects every instruction on line N of the worker's source file, counting from 1. If a line produces several instructions, use the PC to edit just one block.

To select one worker, use `--proc` with its concrete symbol, linked name or name in the defining module, in that order of precedence. For example, [`calculate`](../tests/integration/tooling/middle.vive) calls `a.increment` through a module alias. Use `--proc increment` to inspect or edit the imported worker. If a name matches several workers, choose one of the reported symbols or a unique typed spelling such as `'copy<word>'`.

For a reexported root, `--proc` accepts the public alias or the defining name, including during replay. Write nominal type arguments as they appear in the root file. For instance, in [this hash policy comparison](../bench/hash-bound/dual.vive), `--proc 'policy_find<word,word,RotateBuilder>'` selects one of two policy workers. The loop report uses the shortest visible name of each type and breaks ties by spelling.

When specialization assigns new symbols, the graph report pairs them with the original linked instances. The loop report can show several call contexts for the same worker. To inspect a helper with facts from its caller, keep the caller as the root.

To see the packed operations in a [sum of absolute differences](../tests/integration/source_forms/packed_words.vive), select their shared prefix.

```sh
./dev opt inspect core/tests/integration/source_forms/packed_words.vive main --through input --at lane.
```

The two matching SSA instructions are `lane.absdiff` and `lane.reduce_add`. The second consumes the result of the first. Both end in `8`, the lane width in bits. For a signed right shift, `sar` shows the value, shift count and bit width in that order.

To inspect a helper that writes into a caller's buffer, select its worker.

```sh
./dev opt inspect core/tests/integration/typed_lanes/maps.vive scatter --proc put_record --json
```

Here `scatter` lends an eight-byte window of its destination to `put_record` on each call. An `incoming byte extent` is a bound established by every call to the worker. A checked window supplies its count. A successful field access establishes a prefix that later calls can read. At a join only the shorter common prefix is available. Inspect the helper as the export root to start with unknown host lengths. A [package](../design/packages.md) may publish a helper's exact field access when every return agrees. The compiler follows copies and transparent calls to use that access in bounds, width and initialization analyses. A helper with an earlier write before refusal keeps its ordered effects.

Borrow lowering can reuse a word field of a record argument or shared
reference when the loop starts with that value already available. The
first read stays under its original guard. Reuse requires the host or
worker ABI to establish disjoint writable loans and the effect summary
to preserve the argument and its storage. Callback reads retain their
provider effects. A bare worker can receive a writable view into the
record itself, so a store may change what its next iteration reads.

Naming a whole byte window preserves its original range in the loop
analysis. A loop over `src := input[..]` and `dst := output` can use
the same separation evidence as a loop over the two parameters.
[`renderedObjects`](../design/checked-declarations.md#check-proof-coverage)
can check the reached loan statements when another block has a vectorization
hint. Dispatch to a separate range worker can still prevent this check.

A host table lookup preserves bounds on the other slots. For example, after
`key = x & 65535` and `row := table[i]`, a 16-bit store of `key`
needs no value-width check. The lookup and the store still need valid
addresses. The [slot effect proof](../Vive/Core/RangeReference.lean)
covers success and refusal.

When every row in a local byte table has the same known extent, C can
store one width and separate pointers. A helper that returns a fixed
octet array as bytes preserves that width.

| `--through` | What to inspect |
| --- | --- |
| `input` | Checked, specialized procedure before optimizer rewrites |
| `borrows` | SSA after borrow lowering |
| `constants` | SSA after constant propagation |
| `accesses` | SSA after access simplification and pruning |
| `calls` | Graph after call planning and context specialization |
| `bounds` (default) | Ordinary, guarded and full worker decisions for each access |
| `guards` | The outcome selected for a folded ordinary word comparison, operand bounds and their origins |
| `frontier` | [Descriptor, index and gap for each incoming edge](#inspect-the-inputs-to-a-byte-access) at the typed byte access selected with `--at`. |
| `loops` | Candidate loop implementations, selections and reasons |
| `c` | Complete C translation unit for the reachable export named `vive_probe` |

The [graph rewrite](../Vive/Core/Optimize/Rewrite.lean) ends at `calls`.
If a protocol in the original graph would prevent a host call,
[Reference admission](../Vive/Core/Reference/Callable.lean) checks whether
that protocol is still reachable after the default rewrite. Reference
executes the original workers. [Native planning](../Vive/Core/Optimize/Pipeline.lean)
computes bounds and loop schedules for the retained workers. Each
[procedure plan](../Vive/Core/Optimize/Program.lean) records the decisions
the emitter will use. For a successful optimizer run, [`run_planned`](../Vive/Core/Optimize/PipelineProof.lean)
relates the worker’s bounds table to the final graph and its inputs.
[`frames_routed`](../Vive/Core/Optimize/WorkersProof.lean) traces the direct
calls in its native frame to targets in the same graph.

For `bounds`, `guards` and `frontier`, inspection computes facts across
the reachable graph and builds a local plan only for the selected worker.
[`runWorker?_eq`](../Vive/Core/Optimize/PipelineProof.lean) proves this lookup
agrees with selecting the worker from the full Core plan given the same
graph, root, policy, pass options and effect context.
For successful native preparation with the default bank and row-image
settings, [`prepared_lookup`](../Vive/Core/Native/BoundsProof.lean)
also identifies that plan in the native worker frames.

The `guards` stage uses the host export's loan rules. A probe reads the worker plan that produced its C. `boundsAvailableInProduction` says whether native lowering already had a word bounds certificate. If it did not, inspection can compute one for the selected comparisons. For example, in [`observe_field`](../tests/integration/checked_optimizer/hosts.vive), constant propagation can reuse a record field across a disjoint byte store. Disabling `constants` makes the store need the bounds table.

For `loops`, the candidate's `index` identifies it in saved profiles and `width` distinguishes lane choices. A selected byte fold or record read reports `readView`, `publishes`, `exit` and `fallback`. A record also reports `shortRow`. A complete exit names the target or returned values. For a record read, the [exit checker](../Vive/Core/Optimize/TerminalWords.lean) traces each returned word through copies and jumps using constant stack space. A scalar exit names the point where checked execution resumes.

A loop can pass `previous := j -% 1` to a worker and then assign
`j = previous`. The trip analysis follows that decrement when the
worker keeps the input word on both ordinary replies. A write on
refusal can change the next iteration's index.

For an indexed read, the loop report gives the table prefix the keys
can reach. Byte views use bytes. Typed arrays, buffers and slices use
elements. When an integer lookup uses an owned table and every stream
fits, the native loop can use the entire span. It reads the byte-view
base addresses once and keeps the element reads in their original order.
A borrowed typed table with no failing lane test can use the same
prefix in groups of the selected width. The final partial group
reads and writes in order, even when the entire row is shorter than
one group.

A counted loop that fills consecutive cells through a byte view passed
by address can load the destination pointer once when all other writes
update private scalars. The fitted path checks that the stores fit and
that the writable bytes lie outside the descriptor holding the pointer
and length. If a store can overwrite the descriptor, the original loop
rereads the pointer on each iteration. A short view keeps the complete
cells written before refusal. [Cell store example and overlap test](../tests/integration/checked_optimizer/host_driver.c)

A loop that dispatches on one stable value can use a fitted map for
each explicit key and for the default. In `selected_word`, mode 3
flips low bits, mode 5 reads a second stream, and the default XORs
the input with the runtime mode. The planner walks the default path
once. For each distinct equality it saves the state just before the
test and resumes from there to plan the matching arm. An allowance
based on loop and frame size covers the saved states, key comparisons
and work to finish the arms. If these cost too much, the planner keeps
a common loop. A failing read resumes at its original position after
all preceding stores.

A loop can select its input from a separate byte view or the destination by
testing the input length. Inspection reports the stable comparison and the
spans in each arm. In `selected_square`, an empty source selects the old
destination. Each arm can process groups of FP32 squares because its reads
and writes fit and the result has a canonical NaN. A short input commits
the same complete elements before returning failure.

```sh
./dev opt inspect core/tests/integration/typed_lanes/maps.vive selected_square --through loops --json
```

```sh
./dev opt inspect benchmarks/studies/surface/crc32/bit_steps.vive update_bits --through loops --json
./dev opt inspect benchmarks/studies/core/scoped_history/records/source/root_partial.vive root_partial --through loops --json
```

`compare` shows how disabling a pass changes the result. For SSA and
bounds reports, both runs start from the same [concrete worker selection](../Vive/Compiler/Opt/Selection.lean)
and compute their own optimizer decisions. Repeat
`--without` to disable several passes. You can select `borrows`,
`constants`, `accesses`, `contexts`, `variants`, `difference-bounds`
or any of the passes below. The [native exporter](native.md) takes
the same switches. Inspection and C export also accept module
selections and native trust grants.

- `slot-restore` keeps the vacancy check and full write when a procedure
  puts a removed item back. Use `--emit c` to see which fields the normal
  build writes after an [edit](../design/packages.md#keep-private-state-between-c-or-c-calls).
  [Measure a wide-row update](../../benchmarks/cases/core/optimizer/slot_restore/README.md)
  with both settings.
- `element-check` keeps the presence test on each indexed borrow, slot lookup
  or take. The normal build reuses the outcome of an earlier lookup when
  the same element and index survive every path to this instruction. For a
  dense borrow it also uses a strict comparison against the measured length.
- `word-guards` isolates native branch folding from other consumers of an operand bound.
- `derived-folds` disables symbolic derivation of byte recurrences. Explicit table folds still apply. The `linearFold` growth estimate includes its immutable table. A supplied deployment budget counts constants, while the default speed policy limits instruction expansion.
- `loop-lowering` selects scalar C for planned loops. Other passes can still simplify the scalar body.

## Capture, edit and replay

Capture the Opus example to investigate it on another checkout. Reduce it to a smaller program that still proves the selected access, then emit C from that reduced input.

```sh
out=$(mktemp -d)
./dev opt repro core/tests/fixtures/media/opus.vive opus_head --out "$out/opus.vir"
./dev opt replay "$out/opus.vir" --at 'bytes.load channels' --json
./dev opt reduce "$out/opus.vir" --at 'bytes.load channels' --keep proved --out "$out/short.vir"
./dev opt replay "$out/short.vir" --emit c --out "$out/short.c"
```

A `.vir` contains editable JSON with the linked declarations, module choices, typed worker frames, entry and exit occupancy, and instruction blocks with success and refusal edges. Choose a root declared locally or published by the root file. If it forwards `pub import pages (read as load)`, capture and replay both accept `load`. The snapshot keeps the selected spelling and resolves it against the saved modules. Capture derives the frames and saves the module texts from the same admission. The original files can then be removed. Replay and refresh check the saved module texts with the current file reader, including the public template reads selected by those declarations. Replay then checks the frame layouts, admits the edited graph and recomputes SSA identities and optimizer facts. Supply trusted native grants at replay time.

For a [bundled import](../tests/integration/optimizer_replay.py) such as `std.utf8`, replay uses the dotted name from the saved source. If an older snapshot used the SDK path as its worker prefix, run `./dev opt refresh OLD.vir --out NEW.vir` and reapply any block edits to the new frames.

| Change | How to make it |
| --- | --- |
| Replace one instruction | `./dev opt edit FILE.vir --proc NAME --at PC --replace 'INSTRUCTION' --out NEW.vir`. Copy the saved slot names, including `%0` or ``#`result`` for a generated place. Single quotes keep the backtick literal in the shell. Admission can insert cleanup and renumber PCs. |
| Change control flow | Set the block’s `success` and `refusal` PCs in the JSON, then replay it. For `branch`, these PCs replace the two displayed source labels. |
| Change a declaration, type, frame layout or capability | Edit the saved module text. Run `./dev opt refresh FILE.vir --out NEW.vir` to regenerate frames. |
| Preserve a decision | `--keep proved` or `--keep kept` follows one access by source location as PCs change, preserving its inequality and deciding pass. |
| Preserve a failure | `--keep mismatch` follows the first differing stage, field and kind, including a mutable byte offset, exit direction or native process exit code. |
| Preserve an application-specific symptom | `--oracle /path/to/executable` passes the candidate, root and input arguments to an external test. Exit 0 keeps the candidate, exit 1 discards it, and any other code reports an oracle failure. |

If the instruction tokens stay the same, a layout query keeps its resolved type and a literal lookup keeps its table from the embedded source. You can adjust whitespace between tokens or add a trailing `#` comment without losing those operands. To change the type or table, edit the module and run `opt refresh`.

An edited call follows the [Core call policies](../spec/SPEC.md#isolated-calls-and-permitted-effects). For example, `call.permit[read@fd] read_fd fd` allows a read on input 0. Use `call.isolated` to require an isolated callee. The [frame reader](../Vive/Compiler/Opt/Frame.lean) preserves these policies when translating block edges back into Core.

In an edited block, `call f with else` passes the slots named `with` and `else`. A window such as `data[i,size]` reads both slots in the caller’s body, including any updates to a value parameter. If `set size i` made the two values equal, editing that assignment changes just the length.

Two modules can each declare a private `helper`. An [imported family](../tests/integration/optimizer_replay.py) can select its own private worker for a method call in another module’s procedure. To edit the operands, keep the saved target (for example, `helper@3`). Replay gets the worker’s type arguments and private issuer from the checked module images. A replacement callee must be visible to the caller.

If a layout or template source line changed, replay names the worker and reports the slot, slot counts or line numbers that differ. Keep the original and run `./dev opt refresh FILE.vir --out NEW.vir`. Refresh rebuilds every frame from the embedded modules. Reapply any block edits to the new file and check that the symptom still occurs.

For evenly spaced tags with gaps, such as 2, 4, 6 and 8, `nameof(Kind, i)` can use fewer slots. [Refresh draft 490 cases](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/docs/migration.md#refresh-a-saved-optimizer-case) if replay reports a frame mismatch.

When the saved blocks match the linked declarations, the reducer tries removing groups of declarations, then smaller line ranges. It uses procedure headers from the checked program to group the lines in each module. Within each module, it retries individual groups and lines until a pass removes nothing. This lets it remove an earlier helper after deleting its last caller. Removed lines stay blank so the retained instructions keep their original locations. Each source candidate must pass admission and reproduce the symptom with freshly generated frames. Finally, the reducer removes blocks and checks each candidate against the last accepted declarations. If the input already has graph edits, reduction starts with the edited blocks and keeps the source intact.

With `--keep mismatch`, the reducer runs Reference first. If the expectation rules out the saved symptom, it skips the native build. It runs both executors on each accepted candidate. An oracle can run `core/.lake/build/bin/vive opt replay PATH ROOT` directly.

## Compare behavior and measure performance

Probe the same parser with a 19-byte header, then shorten the requested window to 18 bytes. The two executions exercise success and refusal respectively.

<!-- vive:run -->
```sh
packet=hex:4f707573486561640102380180bb0000000000
./dev probe core/tests/fixtures/media/opus.vive opus_head "$packet" 0 19 --expect '{"status":"ok","result":[2,312,48000,0]}'
./dev probe core/tests/fixtures/media/opus.vive opus_head "$packet" 0 18 --expect '{"status":"err","result":null}'
```

For 19 bytes, both executors should return `[2, 312, 48000, 0]`. For 18 bytes, the result is null. In both reports, `match` should be true. Like `vive run FILE NAME`, the probe accepts integers, decimals or `bits:WORD` for floats, `true` or `false`, `hex:` byte pairs and `span:` comma-separated words.

The probe compares Reference with a public C entry compiled by `CC`. For workers that use saved words or thread launch, it also links [the frame runtime](../runtime/runtime.c). Both `./dev probe` and `./dev opt probe` accept `--runtime DIR` to select the headers and `runtime.c` for this run. Pass it again when replaying a saved case. With `./dev probe --assembly`, the saved assembly uses the same headers.

The probe compares the exit, its ordered payload and all persistent edits. If the declaration returns values on refusal, the probe calls a struct-returning wrapper and checks those values under `error`. Otherwise it uses the pointer wrapper and checks that refusal preserves every output sentinel. See [named host results](../bench/host-results/README.md).

Try the [packet reader](../../surface/spec/examples/observations.vive) to check a loan.

```sh
./dev opt probe surface/spec/examples/observations.vive packet -- hex:0003410042 0
```

Both reports should contain `"result":"hex:410042"` and `"edits":{"pos":5}`. For a byte or typed window on either exit, the probe checks the length and address within the input before reading the bytes. A wrong interval gives a `window` difference even if the contents agree. Empty windows retain the parent’s address.

Typed window inputs use `hex:` with complete elements. Reference uses little-endian storage. C uses native byte order. The caller aligns its input arrays for the reachable C layouts, as Reference assumes. Offsets inside a byte array still have to satisfy the element’s alignment. Try a subrange of two padded records.

```sh
./dev opt probe surface/spec/examples/observations.vive cells -- hex:01cc112200bb3344 1 2
```

The procedure edits the first record and returns the second. Expect `"result":"hex:00bb3344"` and `"mutableBytes":[[1,204,2,1,0,187,51,68]]`. The returned length is one element. Its snapshot includes all four bytes.

Pass a public, copyable `repr C` record or fixed array as one JSON argument, such as `'{"ready":true,"score":258}'` or `'[1,2]'`. The probe compares initialized fields in results and edits on either exit. Try returning a record on success and the input window on refusal.

```sh
./dev opt probe surface/spec/examples/observations.vive read_cell -- hex:01cc0201 0
```

Both results contain `{"ready":true,"score":258}`. The record omits the padding byte `cc`. Index 1 refuses with `"error":"hex:01cc0201"`, including that byte. On a mismatch, `firstDifference.path` follows field names and array indices to the differing value. For other object results, use a wrapper that returns a supported value.

For a scalar or supported C value `T`, pass `&T` as one JSON value and `T[]` as a JSON array. Try two lenders.

```sh
./dev opt probe surface/spec/examples/observations.vive tagged -- '[5,7]' '[5,7,9]'
```

Success returns `"hex:050709"` from the second input. Replace the second argument with `'[]'` to get `"error":"hex:0507"` from the first. The probe checks the byte address when Reference retains the complete backing of the result’s sole declared octet lender. If a nested resident slice loses its original offset or several resident inputs can lend the same result, use an external oracle for its address.

Floating results are compared bit for bit. For example, `0.0 / 0.0` can give quiet NaNs of opposite signs. A mismatch there can be a [permitted arithmetic result](../design/ieee/README.md). Bit transport must preserve the entire payload. An application with external providers may need its own oracle.

### Reproduce a wrong result

Pass `--expect JSON` to check the reference result against an independent expectation. This example intentionally supplies the wrong pre-skip value, 313. **The probe exits 1.** `firstMismatch` is `reference` and `firstDifference` identifies `["result","preSkip"]` with actual value 312. The two executors still agree, so `match` is true.

```sh
out=$(mktemp -d)
./dev opt probe core/tests/fixtures/media/opus.vive opus_head \
  --save-case "$out/opus.vir" --expect '{"status":"ok","result":[2,313,48000,0]}' \
  -- hex:4f707573486561640102380180bb0000000000 0 19
```

Continue in the same shell. Reduction should succeed, and probing the reduced case should reproduce the difference with exit 1.

```sh
./dev opt reduce "$out/opus.vir" --keep mismatch --out "$out/short.vir"
./dev opt probe "$out/short.vir"
```

`--expect` accepts Unicode text as literal UTF-8 or JSON escapes, including UTF-16 surrogate pairs.

`--save-case` captures the admitted program and inputs before execution, then adds the first difference on failure. It records the expectation, disabled passes and active loop profile, as does `opt repro`. Both `./dev probe` and `./dev opt probe` reuse the saved inputs and expectation by default. Supply `-- INPUTS...` to try new inputs. To compare just the two executors on the reduced case, run `./dev probe "$out/short.vir" --expect null`. This clears the expectation for this run. `opt replay FILE.vir --through loops --json` shows the offers selected under the same profile as `--emit c`. `VIVE_LOOP_PROFILE` overrides a saved profile for either command. Replay uses the current runtime and `CC`.

Reference replay accepts the same [positional inputs](../spec/SPEC.md#reference-execution-options) as `run`. Replay and probe use the type names visible at the saved root when reporting an out-of-range integer.

### Interpret the timing fields

| Field | Interval |
| --- | --- |
| `referenceNs` | Reference execution and result collection after argument decoding |
| `coreAdmissionNs` | Core loading and admission |
| `coreExportNs` | Worker selection if needed, optimization and C export |
| `cCompileAndLinkNs` | C compilation and linking |
| `nativeCallNs` | One call inside the native process |
| `nativeProcessNs` | Process launch through output collection, including the call |

The [host call](../Vive/Compiler/HostCall.lean) binds the same arguments and result slots for the typed file runner, packages, the editor and probes. A native probe also [renders a C caller](../Vive/Compiler/Opt/ProbeCaller.lean) and [compares its outputs](../Vive/Compiler/Opt/ProbeResult.lean) with Reference. The timers above exclude argument decoding and writing the caller.

For an unedited snapshot, Core selects the concrete workers during admission. A block edit can change which workers are reachable. With `--save-case` on a source file, it selects them while creating the snapshot. C export reuses that selection and checks the native grants. Snapshot I/O and the optional guard report fall outside the timing fields.

A single native call can be shorter than the clock resolution. For a calibrated comparison, follow the [benchmark guide](../../benchmarks/README.md). Add `--benchmark CASE` to `./dev probe` to run a named workload with C++ and Rust controls. With `--without PASS`, the driver also builds a normal Vive arm from the same checkout. Compare each arm's emitted C and check the manifest for the disabled passes.

### Probe a Surface entry

Use `--line N` to map a line in a value function or a framed procedure to checked Core instructions. The probe uses `core_entry` from the source map to run the exported procedure. `--expect` can expose a lowering error that affects both executors.

```sh
./dev probe surface/tests/numeric/shifts/candidate.vive keep 2 \
  --line 11 --assembly --expect '{"status":"ok","result":2}'
```

The driver saves the generated Core, source map, checked snapshot, C and JSON report in a fresh directory. `--line`, `--assembly`, `--out-dir`, `--core-library` and `--calls` each request a mapped export. Use `--surface` alone to retain the same artifacts with default options. `--out-dir DIR` chooses the parent and `--save-case FILE.vir` sets the snapshot path. Reported paths follow symbolic links in the temporary directory so they match Core’s source locations.

If a tool fails, open `report.json` for the last `stage`, the tool's `exitCode` and any `diagnostic` it wrote to stderr. A completed comparison can still fail. Check `firstMismatch` and `firstDifference` alongside `reference` and `native`.

The entry and `--core-library` provider can name standard modules. From the checkout root, `./dev probe std.utf8 valid hex:c3a9 --core-library std/utf8.vive` calls the Surface function with the Core validator. Both executors return 1 for the UTF-8 encoding of é.

For value functions, `--calls shared` retains helper boundaries. `--calls auto` reports the chosen strategy and reason in `callSelection`. The same field explains when the default strategy falls back to sharing. [Call planning](../../surface/CALL_SHARING.md)

With `--line N`, `mappedInstructions` shows that line of the entry file. The full source map can include imported files. Comparisons in the entry worker include guard decisions and operand bounds from the same checked input as the probe. Replay a reported guard with `./dev opt replay SNAPSHOT --through guards --at PC`.

For a shared helper, find its procedure name in `entry.vive`. Run `./dev opt replay SNAPSHOT --proc NAME --through guards --json` to read its comparisons under `solver.guards`. On a Core file or saved graph, `./dev opt probe FILE ROOT --through guards` adds these decisions to the execution report. Use `--proc` and `--at` to select a worker and site.

The snapshot captures the resulting Core. To test a frontend change, rerun the probe from the authored source. `surfaceExportProcessNs` includes frontend launch and loading.

Run `./dev check optimizer bounds` to exercise the optimizer tools and byte bounds in one build. Use `./dev check optimizer --match optimizer_replay.py` for [block edits and linked replay](../tests/integration/optimizer_replay.py) or `./dev check optimizer --match Decisions.lean` for optimizer decisions on the checked fixture. For Surface shifts, run `./dev check surface --test component.test_shifts`. See the [test map](../../docs/repository-architecture.md#test-locations-and-entry-points) and [Surface test guide](../../surface/TESTING.md).
