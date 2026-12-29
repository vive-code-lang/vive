# Using and upgrading the CPU profiles

Start with the [package guide](../../core/design/packages.md) to build a program, library or test. A package can combine Surface functions and physical Core procedures. Core checks the selected declarations together. For a native build, the compiler emits C and invokes the host toolchain. An exported entry must satisfy the host ABI as well as the language rules. [Surface CPU rules](../../surface/spec/SPEC.md#typed-cpu-programs) · [Core CPU rules](../../core/spec/SPEC.md#typed-cpu-programs)

## Supported targets

The paired CPU profile supports the following interfaces on **Linux x86-64** and **macOS arm64**. Check the requirements of the interface your program uses.

| Interface | What the caller or build supplies |
| --- | --- |
| Source checking and Core Reference | A checked procedure and valid inputs. Reference executes modeled operations. Use a model or a native caller for foreign code. |
| Native programs, tests and libraries | A C compiler, headers, linker and libraries for the target. CPU-specific assembly, ambient floating-point operations and vector instructions have their own requirements. Portable packed word operations can use scalar code. |
| C objects and scoped C or Rust borrows | Declare `x:T` to copy a `repr C` product or fixed array, `x:&T` to lend it for reading, or `edit x:T` to let the worker update the caller's object. Supply live, correctly aligned objects and disjoint storage for exclusive access. An edit completed before refusal remains visible. [C object rules](../../core/spec/SPEC.md#native-c-wrapper) |
| C or C++ inline calls | List the exported C symbol in `[native].inline` and include the generated header. A direct call can use the checked workers in the header. Taking the function’s address uses the linked symbol. `VIVE_INLINE_FN(symbol)` selects the local header function for a callback. To [forward a store](../../core/design/packages.md#forward-a-store-from-an-inline-entry), link the matching library even for direct calls. [Package example](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller) |
| Floating-point operations | Grant the declaring module to use the caller's rounding and subnormal controls in an ambient calculation. Reachable ordinary floating arithmetic still imposes its environment requirements. Exception flags in a selected native region follow the target loop. [Ambient grants](../../core/spec/SPEC.md#declaring-ambient-operations) · [Loop policy](../../core/spec/SPEC.md#native-loop-arithmetic) |
| Native assembly | Grant the declaring module and build for the minimum CPU your callers need. The first supported alternative runs. If none qualifies, the procedure takes its refusal exit. On x86-64, spell out each required `cpu.NAME` predicate. [Feature selection](../../core/spec/SPEC.md#native-assembly) |
| Borrowed plugin interfaces | A matching table and state, with the library loaded throughout the calls. [Plugin example](../../core/tests/integration/open_interface/README.md) |
| Files, TCP, child processes and synchronized tasks | POSIX and pthreads. The root package grants the declaring modules. The OS and its providers perform the operations. [Service example](../../examples/durable-kv/README.md) |
| Debugging and editor queries | Native debug information and the language server. macOS builds can supply a dSYM. Optimization can merge or remove source sites. [Debugger](../../core/design/debugging.md) · [Editor](../../editors/vive/README.md) |

The experimental **owning Rust adapter** supports selected little-endian ELF profiles on Linux x86-64. For macOS arm64, choose a supported borrowed export. See [VC-013](../../core/spec/SPEC.md#vc-013) for admission and provider obligations.

The [Python wheel guide](../../python/README.md) lists the hosts on which you can install the compiler. To qualify the resulting program for a deployment target, run the [release clients](#release-checks) on that target. The standalone [numeric research compiler](../vive/18-domain-frontend.md) has its own Wasm kernel target. Full CPU packages on Wasm, Windows and devices fall outside this paired profile.

## Compatibility policy

**A later Vive 1.x compiler and matching standard library must build every valid program from every earlier 1.x release unchanged.** With the same supported target, application dependencies, grants and inputs, the program's observable behavior must satisfy the earlier contract. This covers features introduced after 1.0 too. For example, a program first accepted in 1.2 must keep working in 1.3.

The promise covers documented CPU source in Surface and handwritten Core, standard imports, package declarations and supported host interfaces. A [package](../../core/design/packages.md#choose-a-language-and-compiler-release) declares `language = "1"` independently of its version and optional minimum compiler release. Standalone files use major 1. [Update draft sources by hand](../migration.md) before adopting 1.x.

- **Patch releases** correct bugs within the documented contract. For a soundness fix, name the violated rule. A fix that rejects valid source is breaking.
- **Minor releases** may extend the language and library while preserving earlier programs. Deprecation cannot require a source edit.
- **Major releases** may require migration. Record breaking changes in the [paired references](README.md) with [migration instructions](CHANGES.md).

Experimental features require explicit opt-in and are identified when introduced. A stable feature cannot be reclassified as experimental during 1.x. Timing and unspecified scheduling choices can vary. For nondeterministic programs, each outcome must remain within the earlier contract.

| Boundary | What to review during an upgrade |
| --- | --- |
| Source | New syntax and declarations must preserve existing name resolution, dispatch, inferred types, numeric widths and compile-time generation. An added keyword, competing implementation, required interface member or case in an exhaustive variant can break existing callers. |
| Public signature, fragment or family | Pin the reviewed `signature` or `template` to preserve declared inputs, defaults and referenced layouts. A `syntax` input can name a declaration or supply a label. Exercise the client’s calls to check that each use keeps its documented meaning. [Pin the resulting public declarations](../../core/design/packages.md#choose-which-export-to-pin) for the layouts, prices and permissions the client relies on. |
| Public type | Preserve resolved aliases, arguments used for inference, public field names, order, defaults, case payloads and nested layouts. A procedure can pin unnamed slot types with `referencedTypes`. Adding a field can change which arguments `..row` supplies. Pin the exported `type` in the [package contract](../../core/design/packages.md). |
| Public procedure | Preserve labels, defaults, ordered fields, generic requirements, exit payloads, loan origins, cleanup and visible writes, including partial writes before refusal. Accept all earlier inputs and ownership states without requiring extra effects, waits, permissions or provider trust. Compare [checked signatures](../../surface/EDITING.md) and [package promises](../../core/design/packages.md#pin-a-public-promise). |
| Native ABI | Preserve specified public layouts, symbols, calling conventions and wire values. Ship generated headers and bindings with their matching library. Internal worker names and frames may change. |
| Packages and caches | Rebuild compiled `.vpkg` archives and native clients for the chosen compiler and target after an incompatible change. Treat an archive as trusted compiler output. Regenerate caches and intermediate files across incompatible revisions. |
| Persistent data | Specify byte order, widths, tags, validation and migration in the application codec. An in-memory `repr C` object includes target-specific padding. Test the new reader against data written by the previous release. |

If an upgrade makes an existing call ambiguous or requires another annotation, report it as a compatibility regression. For a reproducible build, pin the compiler and matching library revision. Keep `vive.toml` and `vive.lock` together and record the target, flags, grants and dependency revisions. When upgrading the toolchain, refresh lock entries for bundled dependencies. An editable dependency's contents come from its working tree.

## Release checks

1. Review the [changes](CHANGES.md) since the pinned edition. Identify the affected public declarations, host clients and stored formats.
2. From the repository root, run `./vive deps DIR` with the package directory in place of `DIR`. Review the selections. Use `./vive lock DIR` to record a deliberate change. Run `./vive check DIR --locked`, `./vive build DIR --locked` and `./vive test DIR --locked`. The [package tutorial](../../core/design/packages.md) includes a project with both a program and a test.
3. On each deployment target, install the [Core toolchain](../../core/README.md#try-it) and Clang, a linker and Rust. For the native debugger client, put LLDB on `PATH` or install GDB and `addr2line` from GNU Binutils. On Ubuntu, run `sudo apt-get install gdb binutils`. The package client exercises ThinLTO. On Linux, if `ld.lld` is on `PATH`, it must be able to read the LLVM bitcode produced by your Clang. An “Unknown attribute kind” diagnostic includes the producer and reader versions. Select a compatible linker in `PATH` and rerun the harness. From the repository root, run the CPU harness below. It builds the Surface tools and the [Core clients’ prerequisites](../../core/tests/run.py) before executing each client in the [conformance table](../../core/spec/SPEC.md#cpu-conformance).

   ```sh
   report_dir=$(mktemp -d)
   python3 scripts/specs.py --cpu-conformance "$report_dir/cpu.json"
   ```

4. Check the exit code. The report records the revision, host, toolchains and every client's status, stdout and stderr. A failed client appears in the report with its command. A setup failure before the clients start can stop the harness before it writes a report. Keep the report for each target with the release evidence.
5. Run the [affected Core and reader checks](README.md#normal-commands) and exercise your application on the destination host. For a storage service, test journal recovery and concurrent commits across the upgrade. The [durable key-value study](../../benchmarks/studies/durable_kv/README.md) shows how to check those outcomes independently of timing.

[Wheel CI](../../.github/workflows/wheels.yml) runs this same CPU command from source
after the installed wheel smoke tests on Linux x86-64 and macOS arm64.
Download the matching `cpu-<platform>` artifact and check the revision and
client results in `cpu.json`. A run that fails during setup may lack a report.

To [check both hosted reports](../../scripts/check_cpu_reports.py), use
the full commit from the run, available in the local Git history. Choose a
fresh directory so a missing report cannot pick up a previous download.

```sh
report_dir=$(mktemp -d)
gh run download "$run_id" --pattern 'cpu-*' --dir "$report_dir"
python3 scripts/check_cpu_reports.py "$candidate_sha" "$report_dir"
```

The reader compares the hosts, revisions, client IDs, commands and exits
with the manifest at that commit. Exit 0 requires two complete passing
reports. Inspect `failed` for client exits and `error` for missing or
inconsistent evidence. Check the workflow conclusion separately: a report
does not attest to the checkout contents or replace the wheel smoke tests.

Before staging a **draft preview**, download all artifacts from that
same successful run into a fresh directory. From the repository root:

```sh
wheel_dir=$(mktemp -d)
gh run download "$run_id" --dir "$wheel_dir"
python3 -m scripts.check_preview_wheels "$candidate_sha" "$wheel_dir" > "$wheel_dir/SHA256SUMS"
```

Require exit 0 before using the checksum file. The [wheel reader](../../scripts/check_preview_wheels.py)
checks all three archives against the selected Git edition, including
the Python preview version, numeric compiler release, platform tags,
SDK revision, notices and every `RECORD` entry. A green result verifies
the downloaded contents, not their origin or native behavior. Linux
ARM64 still has wheel smoke coverage only.

A target run qualifies its recorded cases and toolchain. For a formal claim,
read the theorem, modeled operations and assumptions in the
[coverage report](../../core/design/checked-declarations.md#check-proof-coverage).
Native code generation, foreign providers and the OS each have their own
trust boundary.

`sourceProgram` and `sourceFramed` trust Surface to expand fragments and
resolve names in their defining scopes. `nativeBounds` and `nativeTransfers`
check the resulting descriptors and transfers. For example, a two-byte
write and an eight-byte write can both fit the same buffer. If expansion
selects the wrong imported layout, all four claims can be proved even
though the write changes six bytes the program must preserve. The 1.x
contract still requires the correct layout. Check the resulting bytes
against the source program's expected edit, including the untouched tail.

### Replay unchanged 1.x source

First [compare standard library declarations](../../core/design/packages.md#compare-standard-library-releases) with the preceding 1.x release. Then run the [1.0 clients](../../core/tests/integration/compatibility/1.0/check.py) on the candidate compiler.

```sh
python3 scripts/specs.py --client source-1.0 --fixture \
  source-1.0-drop-owner source-1.0-wrong-backing source-1.0-concurrent-edit \
  source-1.0-partial-grant source-1.0-cancel-held
```

The [packet reader](../../core/tests/integration/compatibility/1.0/packet.vive) starts one byte into the source. A short payload leaves the destination intact. A short destination retains the bytes written before refusal. The [quote](../../core/tests/integration/compatibility/1.0/quote.vive) reads the first argument before the second edits it and distinguishes a default fee from a fee supplied by a record. The [ticket](../../core/tests/integration/compatibility/1.0/ticket.vive) returns a taken resource on each exit. Reference and generated C must agree with the original expectations. The checker rejects a lost owner and a loan from the wrong backing.

It also rejects a [concurrent edit](../../core/tests/integration/compatibility/1.0/concurrent-edit.vive)
while a sibling reads the same bytes. A [grant to read one handle](../../core/tests/integration/compatibility/1.0/partial-grant.vive)
cannot authorize a helper to read a second. If [polling for cancellation](../../core/tests/integration/compatibility/1.0/cancel-held.vive)
can return with a lock held, the worker cannot promise `deadlock_free`.

`edit_packet` uses the cursor in byte zero to select a 16-bit cell. Its
right-hand side advances the cursor. The update still reaches the original
cell in either byte order, and the caller reads back a big-endian word.
If the cell is incomplete, the read fails before the cursor advances.

The [partition caller](../../core/tests/integration/compatibility/1.0/partition.vive)
lends the two sides of a byte window to parallel workers as `mutview<u8>`.
After launch, each nonempty side keeps its mark even when either worker
refuses a length below 2. A cut past the end refuses before launch.

The [traversal client](../../core/tests/integration/compatibility/1.0/traversal.vive)
edits a copy and reads the original through a loan. A paired loop checks
lengths before writing. An explicit `over` can write a prefix before
refusing. A `set` binder updates before the filter and keeps its old value
on empty input. `each` constructs both rows in order. `all` and `any`
skip the second read once the first decides the result.
With statically expanded operands, `order` returns 1245. The calls for
1, 2, 4 and 5 update the trace in that order. Those for 3 and 6 never run.

The [purchase](../../core/tests/integration/compatibility/1.0/purchase.vive)
passes `item` and `shipping` as the worker’s `cost` and `freight`.
The worker debits a private copy of `funds`. If both debits succeed,
the caller returns the balance plus a rebate on the item. If either
debit fails, the caller returns the original funds.

The [prefix caller](../../core/tests/integration/compatibility/1.0/prefix_sum.vive)
passes its `header` group to an [imported fragment](../../core/tests/integration/compatibility/1.0/byte_prefix.vive).
The fragment’s own `header` borrows a byte prefix. Its quoted input
`take` still selects the caller’s size. Two bytes `FF 00` give
`2 + 255 + 0 = 257`. A size beyond the input length refuses.

The [map caller](../../core/tests/integration/compatibility/1.0/map.vive)
splices `ReadMap` from `std.owned_hash_map` into a generic lookup.
An existing key keeps its value of 11 after `map_insert_if_absent`
and a refused `map_try_insert`. The caller passes the returned key
and value to `map_put`, reads back 33 and refuses on a missing key.

The [invoice](../../core/tests/integration/compatibility/1.0/invoice.vive)
imports [`Receipt`](../../core/tests/integration/compatibility/1.0/rates.vive)
as `Sale`. Its second result defaults to a price of 5. The same family
adds the provider’s fee of 3 per item and the buyer’s fee of 7 per shipment.
The last accepted quantity yields the largest word. One more item refuses.

The [counter](../../core/tests/integration/compatibility/1.0/counter.vive)
reads binary32 bits and truncates the sample toward zero. The byte input
sets the width of the generic increment, so 255.75 gives a word result
of 0. A sample of 256 refuses before the increment.

The [crossing detector](../../core/tests/integration/compatibility/1.0/crossed.vive)
refuses a pair of binary64 samples if either is NaN. It returns `true` if
exactly one sample is below zero. Both signed zeros are nonnegative.

The [meter caller](../../core/tests/integration/compatibility/1.0/readings.vive)
checks value inputs, spreads and named arguments. In `readings`, the
caller saves the original field, resets the meter to 2 and passes both
the saved and current values. In `ordered_readings`, the last operand
performs the reset. All three earlier inputs see the original count.
Given 7, the two procedures return 729 and 784 respectively.

The [nested workers](../../core/tests/integration/compatibility/1.0/worker_columns.vive)
open the fields of each worker's `Pair` through `Fields`.
The caller supplies the tens digit. The inner worker takes the units
digit from its own `left` field. Given 6 and the pair (7, 5),
`column_digits` appends 57, 67 and 77. In `selected_pair`, the
outer worker's `left` is 2 and the inner worker's is 9.
`read_digits` opens `reading.left` on both borrowed and value inputs.
`numbered_digits` selects fields `v3` and `v4`.

The [importing caller](../../core/tests/integration/compatibility/1.0/worker_client.vive)
declares `row:u8`. The [provider](../../core/tests/integration/compatibility/1.0/worker_defaults.vive)
declares `row:Pair`, so its worker borrows a `Pair`. Given 5, selecting
`left`, selecting `right` and forwarding `left` produce 59, 55 and 59.
The result is 595559.

The [status reader](../../core/tests/integration/compatibility/1.0/status.vive) imports two renamed declarations. It relies on the private layout’s byte order and the table’s row boundaries, including an empty row.

Keep these sources and expected observations unchanged. For each minor release, add a sibling directory for its new features and register its clients alongside the earlier ones. A finite corpus can expose a regression. Passing it does not establish compatibility for every valid program.

### Replay selected CPU clients

Use IDs from the [CPU conformance table](../../core/spec/SPEC.md#cpu-conformance)
or the report to rerun a failing client with its build prerequisites.
For example, run the native debug and returned-index clients together.

```sh
python3 scripts/specs.py --client native-debug return-bounds
```

Use `CC=clang python3 scripts/specs.py --client ambient-rounding` to check
floating-point behavior. The client builds generated workers with the package
release flags (`-std=c11 -fPIC -O3`) and checks the sign of zero before and
after a callback changes the rounding mode. It also runs with explicit
rounding and contraction options.

The command shows each exit code and prints the output of failed clients.
It leaves your report untouched. Run `--cpu-conformance` again for the
complete release report.

Both commands use the compiled [Reference reader](../../core/tests/integration/ReferenceCases.lean)
when a selected client requires it. To compare another build of the reader,
set `VIVE_TEST_REFERENCE_CASES` to its absolute path. For a release run, leave
the variable unset so the clients use the reader built from your checkout.
