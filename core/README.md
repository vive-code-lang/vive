# Vive verified systems core

Use the [optimizer development guide](tools/optimizer.md) to inspect passes, replay a checked graph, or compare Reference and native execution.

Vive is an experimental systems language with a Lean-checked core. Every procedure declares the resources it accepts and what comes back on success and failure. The checker infers the state at individual instructions. A caller can keep part of its state private, pass ownership to a worker, and get the worker's declared result back at join.

Core links imported modules into one checked procedure graph. SSA names the contents of each slot, including records and references. Taking a shared reference preserves the identity of its original place. Inspect a procedure with `lake exe vive ssa FILE PROCEDURE`. Each procedure declares named slots, protocol grants and its two ordinary exits. Calls bind actual slots in callee order. Private locals, borrowed windows and by-value words have the same meaning in a worker, a service or an exported procedure. [Compiler entry](Vive/Compiler/Load.lean) · [Procedure IR](Vive/Core/IR/Program.lean) · [Runnable examples](tests/integration/linked_calls/)

Inspect the loops selected by a normal export with `lake exe vive loops FILE ROOT --proc PROCEDURE --target c --goal speed`. Use `--target rust` for a safe Rust export or `--json` for the individual decisions. [Loop optimizer](design/loop-optimizer.md)

A closed main with one raw word result returns that scalar. A service returns its rows and protocol observations. To inspect either main, run `vive run FILE --observe`. For native receipts, generate C with `nativeC --observe FILE` and compile it and the runtime with `-DVIVE_OBSERVE=1`.

For the modeled scheduler, Lean proves that every finite execution of an accepted program preserves its library invariants. This covers arbitrary recursion and scheduler choices. The raw machine can really lose an owner, read an uninitialized publication or apply a transaction twice when run unchecked. For an admitted executable, the proof tracks actual heap allocations across tasks and call frames. Each has exactly one holder or receipt, and a synchronous heap unwind accounts for every allocation even while other resources are pending. [Whole-program theorem](Vive/Language.lean) · [Executable guarantee](Vive/Model/Scheduler.lean) · [Design and scope](DESIGN.md)

The common control language runs recursive graph traversals, stateful indirect calls and the resource-managing host of a parallel batch indexer. A verified compiler from counter machines establishes computational universality under the usual unbounded-storage model. A separate native experiment compares the indexer's generated file, thread, cleanup and scanning code with handwritten C, C++ and Rust on the same output. [Expressiveness proof](Vive/SystemCounters.lean) · [Systems programs](design/expressiveness.md) · [Native measurements](bench/host/RESULTS.md)

Surface supplies Core source to `Vive.Compiler.load` or parsed modules to `Vive.Compiler.check`. Both return `Vive.Core.Checked`. Imported libraries supply channel, publication and transaction operations on the same procedure frames as words, records and buffers. [Source format](examples/README.md) · [Compiler API](Vive/Compiler/Load.lean)

For checked Core libraries, a frontend can query formal types, ownership on both ordinary exits, returned loan origins and caller-visible nominal declarations. The query is available through Lean and JSON. [Checked declaration interface](design/checked-declarations.md)

Vive ships a vector/stack, deque/FIFO, hash map and hash set as ordinary checked procedures. Their algorithms and private storage layouts are declared in Vive; clients use named frames such as `%Map` without naming the underlying buffer or scratch slots. [Word collections](std/README.md) [Runnable vector example](examples/collections.vive) · [C++ and Rust timings](bench/collections/RESULTS.md)

The [generic vector](std/owned-vector.md), [deque, hash map and set](std/owned-collections.md) store client-defined records with owned fields. Their algorithms, including [structural hashing and equality](std/structural_keys.vive), are Vive source. Failed growth returns the original inputs; keyed removal returns the stored value rather than a copy. [Runnable example](examples/owned-collections.vive) · [Vector timings](bench/owned-vector/README.md) · [Deque, map and set timings](bench/owned-collections/README.md)

Vector shifts, sparse growth, packed-byte maps and compaction completion compile their checked source bodies. Earlier compilers substituted separate C algorithms for those bodies; their recorded timings are historical and do not establish performance after that correction. Allocation/growth, sparse occupancy bookkeeping and structural disposal still use native support. [Current implementation boundary](runtime/README.md)

A helper can borrow a read-only word span from an owner. Indices are relative to the offered range, and nested calls keep the caller's allocation live without copying it. [Source and checker rules](design/expressiveness.md#a-query-that-can-see-only-its-slice) · [Runnable example](examples/read-span.vive)

Libraries can define opaque resources that must be explicitly consumed or transferred. The checker follows that obligation through aggregates, generic calls and fault cleanup. The transaction example keeps a submission pending when a reply is uncertain or belongs to a different instance. [Resource rules and example](std/resource.md)

Use `./vive package` from the repository root to check and link independently built libraries. The package guide includes two clients and a source-free binary handoff. [Core packages](design/packages.md)

## Try it

Run these commands from `core/`. Use the Lean version in [lean-toolchain](lean-toolchain). With a standalone distribution, set `LEAN_SYSROOT` to its installation directory and append its `bin` to `PATH` so the system C compiler stays first. The Lean project has no external package dependencies. On macOS arm64 with standalone Lean 4.19, set `MACOSX_DEPLOYMENT_TARGET=14.0` before building so the resulting executables run locally.

```sh
lake build
lake env lean Audit.lean
lake exe vive run examples/service.vive --lost-ack
lake exe vive run examples/service.vive --cancel
lake exe vive run examples/relay.vive
lake exe vive run examples/chain.vive
lake exe vive check examples/double-release.vive
```

The service combines the FIFO, a published cell, an owned buffer and a transaction. A lost acknowledgment reconciles to one finish receipt. Cancellation before the submission produces an abort receipt. The relay sends the word 713 to a worker over a bounded FIFO. The worker writes that word into its owned buffer and the parent reloads it after join. The graph walk returns digest 284 after visiting four nodes. The last command demonstrates the diagnostic for releasing a buffer a second time. The source syntax and the runnable library packages are described in the [examples guide](examples/README.md).

```sh
lake exe nativeC examples/service.vive > /tmp/vive-service.c
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime /tmp/vive-service.c runtime/runtime.c -o /tmp/vive-service
/tmp/vive-service --lost-ack
python3 bench/native/check.py
python3 bench/collections/check.py
python3 bench/collections/frames.py
```

Native clients can keep a checked slot store alive across requests or supply a reusable workspace for a copied word input. The generated header and the [host export specification](spec/SPEC.md#vc-013---the-selected-host-path-must-admit-the-values) describe ownership and disposal.

The ordinary C backend lowers checked procedures to one worker representation. Services, word and byte exports, copied buffers and owning host methods call those workers through their respective entry wrappers. [Callable ABI](bench/native/README.md#calling-a-core-procedure-from-c-or-rust) The example enables observations to print receipts. A default build retains only the pending FIFO word and returns its success or failure in the process exit status. The benchmark's specialized host emitter lowers the checked indexer plan and its kernel. Native conformance compares return values, bank identities and release histories against the raw machine and independent oracles. In the recorded table-walk benchmark, Vive was 10% slower than Rust and C++ for 8,191 loads. At 4,194,303 loads its paired ratios were 1.001× Rust and 0.987× C++. The Vive application object used 593 instruction bytes versus 416 and 417. The Lean theorem ends at the modeled machine. The C rendering, OS adapters, compiler and hardware have their own evidence. [Procedure lowering](Vive/Core/Native/Lowering.lean) · [Table walk](bench/ordinary/RESULTS.md) · [Generated host](bench/host/HostMain.lean) · [Benchmark and fault data](bench/host/RESULTS.md)

`lake exe nativeC tables FILE` writes one tab-separated row per public literal or computed table, in declaration order. Each row contains its name, unsigned word width in bits and checked decimal values. A C or Rust build can use those values in static initializers without running target code.

`lake exe nativeRust export FILE PROCEDURE` renders the checked graph as safe Rust on 64-bit targets. Word spans and immutable bytes borrow the caller’s storage. A declared host record adds a trait for its reachable field projections. Acyclic helpers can mix ordinary operations with host reads. [Host interface](bench/defradb-ordering/INTEROP.md#direct-rust-host-data)

`lake exe nativeRust export-many FILE PROCEDURE OUTPUT ...` writes each Rust module to its own file. Each distinct source is parsed and checked once, including when entries from different files are interleaved. Roots from the same source can share eligible table initializers. All entries must compile before the command writes any modules.

The entry’s exit declarations determine its Rust return type. Success-only results use `Option`. Identical nonempty results on both exits return the status with the values. Different nonempty result lists use `Result`. A checked byte-window call passes a subslice and restores its caller’s view on return. [Borrowed call examples](bench/read-span/host/calls.vive)

If a branch enters the middle of a loop, the borrowed Rust exporter can emit a
copy of the first lap for that branch. Subsequent laps use the original loop.
The compiler checks the resulting control flow before emitting Rust labels.
Checked comparisons use slice equality when both views cover the span.
When a loop only validates fields at fixed offsets in each record, the
exporter can decide whether every read fits from the slice length, loop bound
and stride. Records can overlap or end before their trailing padding. If a
short read publishes intermediate values, the original error path computes them.
If a complete row overwrites its scratch words using only the cursor and
unchanged inputs, the exporter can skip earlier rows and run the last
complete or partial record to recover the exact result.
When the complete exit returns words from that row, the borrowed Rust
exporter reads only the fields that feed those words. A partial final row
still runs the original checked reads and preserves the words visible on refusal.
Native C workers apply the same record analysis to immutable byte views.
A checked extent covers every fixed-offset read in the final complete row.
A partial row runs its original instructions so callers see the same word
changes on success and refusal, including inside joined workers.
Reads at fixed indices or constant cursor advances can share one bounds
check. Field comparisons still take their original exit when they fail.
A short view executes intervening calls and preserves observable partial
results. Call-free reads at fixed indices or contiguous cursor positions
can share a failure branch when every refusal has the same observable state.
Literal tables use their declared element width.
A `tabulate` helper caches its checked prefix at compile time and executes its
ordinary body for other inputs. [Byte comparisons](bench/optimizer/byte-equality/cases.vive) · [Checked tables](bench/tabulate/rust.py)

The opt-in `nativeOwn` target exports the separate experimental owning-host
profile for admitted non-Copy Rust values inside ordinary Vive owners. Its
[build/export guide](tools/host_owned/README.md) includes the renderer, target
geometry and provider obligations, with a standalone Queue/Pair example.

The earlier Vive compiler is available at the [original design snapshot](https://flow.apps.openai.org/code/openai/openai/blob/81b6797043bb33dbe82459a21805ccd429ab61c3/DESIGN.md?mode=preview).

## Borrowed Rust byte scans

For two counted cursors that advance against one another, the Rust exporter
tests whether their residue classes leave enough space for both widths. It
can return a common stable exhaustion result immediately or compute the
cursor positions, counts and last endpoint writes before the first exhausting
turn. A power-of-two residue also works with wrapping word cursors. Other
divisors require the last possible starts to fit in a word.

The borrowed Rust exporter groups consecutive byte reads controlled by a loop-invariant predicate. A forward entry can skip matching blocks. On the first differing byte, the checked program chooses its original continuation and retains the cursor and last byte. Short input takes its original refusal. [Checked byte predicates](Vive/Core/Optimize/BytePredicates.lean) · [Executable Rust receiver](bench/read-span/host/rust.py)

A search whose first equality advances on a miss keeps its existing lowering, even when a hit leads to another comparison. The [single-exit study](https://github.com/openai/jeffniu-codex-workdir/blob/9a9e631c07cb43c8e66acce33a617516fd7fb623/work/2026-10-26/01a175c3-vive-scoped-loans/optimizer/borrowed-byte-predicates/README.md) and the multiple-exit study used their original compiler revisions.

The multiple-exit study used compiler `2c1f66f1` over the `68688e45` cohort. Its 4,096-byte delimiter scan took 128.44 ns, compared with 132.94 ns in hand-written Rust and 129.44 ns in C++. An immediate mismatch took 12.30 ns versus 4.09 ns on the previous compiler. A late NUL took 188.22 ns versus 129.27 ns in C++. The registered SVG callback and Defra field parser have their own measurements. [Original methods, raw observations and limits](https://github.com/openai/jeffniu-codex-workdir/blob/9a9e631c07cb43c8e66acce33a617516fd7fb623/work/2026-10-26/01a175c3-vive-scoped-loans/optimizer/borrowed-multiexit-scans/README.md)

## Import provenance

This core was imported from the completed systems-language work at commit
`2e1614ad189f911498260097195af4cadc0c304f`. Its source namespace, CLI, C symbols
and examples now use Vive names. The original Git history is retained.
Raw benchmark tables, captured C/assembly/IR and experiment diffs are preserved
unchanged and retain their original labels; they are historical measurements,
not new measurements of this import. The parent repository's Python numeric
frontend and research atlas remain available through `../vive`.

For scoped byte-read and standard-library tests, see the [repository test map](../docs/repository-architecture.md#test-locations-and-entry-points).

### Native code generation and handwritten instructions

The checked optimizer establishes bounds, aliasing, dependence and refusal
behavior. Its C output uses ordinary loops, memory operations, fused math and
lane permutations. Pass the deployment CPU and optimization flags to Clang.
The native loop report describes size and speed plans. Workload profiles can
supply trip histories, replay widths and growth budgets. Host floating-point
admission and restoration live in [the platform adapter](runtime/ieee_control.h).

A Core module can declare a `private asm proc` to issue instructions directly.
The checker binds word operands and borrowed byte views, and checks both exits.
The assembler validates the target instructions and register clobbers. Grant
the declaring module with `--trust-asm-module FILE`. The author is responsible
for the memory accesses and register effects inside the block. Reference and
targets without an applicable variant take the refusal exit, which can call
the portable Vive implementation. [Instruction syntax](spec/SPEC.md#native-assembly)
· [One-word example](tests/integration/native_assembly/main.vive)

Select an implementation for an executable or an entire export graph with
`--use-module FROM TO`. For example, this builds the UUIDv5 port with SHA-1
instructions and produces a self-contained object.

```sh
sha=ports/defradb/sha1
core/.lake/build/bin/nativeC export ports/defradb/docid_v5/uuid.vive docid_v5 vive_uuid \
  --use-module "$sha/block.vive" "$sha/native_block.vive" \
  --trust-asm-module "$sha/native_block.vive" > /tmp/vive-uuid.c
cc -O3 -Icore/runtime -c /tmp/vive-uuid.c -o /tmp/vive-uuid.o
```

The same flags work with `export-many` and apply separately to each group in
`export-local`. Existing native libraries use `private foreign` and their own
`--trust-foreign-module` grant.
