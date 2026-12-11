# Using and upgrading the CPU profiles

Start with the [package guide](../../core/design/packages.md) to build a program, library or test. A package can combine braced Surface modules, indented logical procedures and physical Core procedures. Core checks the selected declarations together. For a native build, the compiler emits C and invokes the host toolchain. An exported entry must satisfy the host ABI as well as the language rules. [Surface CPU rules](../../surface/spec/SPEC.md#typed-cpu-programs) · [Core CPU rules](../../core/spec/SPEC.md#typed-cpu-programs)

## Supported targets

The paired CPU profile supports the following interfaces on **Linux x86-64** and **macOS arm64**. Check the requirements of the interface your program uses.

| Interface | What the caller or build supplies |
| --- | --- |
| Source checking and Core Reference | A checked procedure and valid inputs. Reference executes modeled operations. Use a model or a native caller for foreign code. |
| Native programs, tests and libraries | A C compiler, headers, linker and libraries for the target. CPU-specific assembly, ambient floating-point operations and vector instructions have their own requirements. Portable packed word operations can use scalar code. |
| C objects and scoped C or Rust borrows | Pass a value to copy a `repr C` product or fixed array, `ref<T>` to lend it for reading, or `edit` to let the worker update the caller's object. Supply live, correctly aligned objects and disjoint storage for exclusive access. An edit completed before refusal remains visible. [C object rules](../../core/spec/SPEC.md#native-c-wrapper) |
| C or C++ inline calls | List the exported C symbol in `[native].inline` and include the generated header. A direct call can use the checked workers in the header. Taking the function’s address uses the linked symbol. `VIVE_INLINE_FN(symbol)` selects the local header function for a callback. To [forward a store](../../core/design/packages.md#forward-a-store-from-an-inline-entry), link the matching library even for direct calls. [Package example](../../core/design/packages.md#inline-an-export-in-a-c-or-c-caller) |
| Floating-point operations | Grant the declaring module to use the caller's rounding and subnormal controls in an ambient calculation. Reachable ordinary floating arithmetic still imposes its environment requirements. Exception flags in a selected native region follow the target loop. [Ambient grants](../../core/spec/SPEC.md#declaring-ambient-operations) · [Loop policy](../../core/spec/SPEC.md#native-loop-arithmetic) |
| Native assembly | Grant the declaring module and build for the minimum CPU your callers need. The first supported alternative runs. If none qualifies, the procedure takes its refusal exit. On x86-64, spell out each required `cpu.NAME` predicate. [Feature selection](../../core/spec/SPEC.md#native-assembly) |
| Borrowed plugin interfaces | A matching table and state, with the library loaded throughout the calls. [Plugin example](../../core/tests/integration/open_interface/README.md) |
| Files, TCP, child processes and synchronized tasks | POSIX and pthreads. The root package grants the declaring modules. The OS and its providers perform the operations. [Service example](../../examples/durable-kv/README.md) |
| Debugging and editor queries | Native debug information and the language server. macOS builds can supply a dSYM. Optimization can merge or remove source sites. [Debugger](../../core/design/debugging.md) · [Editor](../../editors/vive/README.md) |

The experimental **owning Rust adapter** supports selected little-endian ELF profiles on Linux x86-64. For macOS arm64, choose a supported borrowed export. See [VC-013](../../core/spec/SPEC.md#vc-013) for admission and provider obligations.

The [Python wheel guide](../../python/README.md) lists the hosts on which you can install the compiler. To qualify the resulting program for a deployment target, run the [release clients](#release-checks) on that target. The standalone [numeric research compiler](../vive/18-domain-frontend.md) has its own Wasm kernel target. Full CPU packages on Wasm, Windows and devices fall outside this paired profile.

## Compatibility policy

Pin the compiler and standard library to a Git revision for a reproducible release. Keep `vive.toml` and `vive.lock` together. Record the paired edition and contract revision, target, flags, native grants and dependency revisions. The lock captures dependency selections. An editable dependency's contents come from its working tree.

| Boundary | What to review during an upgrade |
| --- | --- |
| Source | An additive change preserves the meaning of supported programs. A breaking change to syntax, authority, lifetime, value interpretation or observable behavior needs a new edition, contract revision and [migration instructions](CHANGES.md). An editorial correction can retain both numbers. |
| Public procedure | Compare qualified names, type parameters, requirements, access modes, exit payloads, loan origins and effects. Use `./vive package interface DIR` for a package or the [signature query](../../surface/EDITING.md) for a declaration. A new implementation must satisfy its published contract. |
| Native ABI | Ship the generated header and matching library together. An ABI-compatible update preserves public symbols, object layout and calling convention. Regenerate client declarations when those change. Internal worker names and frames belong to the compiler. |
| Packages and caches | Rebuild compiled `.vpkg` archives and native clients for the chosen compiler and target after an incompatible change. Treat an archive as trusted compiler output. Regenerate caches and intermediate files across incompatible revisions. |
| Persistent data | Specify byte order, widths, tags, validation and migration in the application codec. An in-memory `repr C` object includes target-specific padding. Test the new reader against data written by the previous release. |

If a newly accepted declaration makes a call ambiguous, inspect the diagnostic, qualify the intended declaration or give explicit argument types. At a public boundary, make `val`, `edit`, `take` and returned origins clear in the signature. Review the final application's native grants whenever the selected providers change.

## Release checks

1. Review the [changes](CHANGES.md) since the pinned edition. Identify the affected public declarations, host clients and stored formats.
2. From the repository root, run `./vive deps DIR` with the package directory in place of `DIR`. Review the selections. Use `./vive lock DIR` to record a deliberate change. Run `./vive check DIR --locked`, `./vive build DIR --locked` and `./vive test DIR --locked`. The [package tutorial](../../core/design/packages.md) includes a project with both a program and a test.
3. On each deployment target, install the [Core toolchain](../../core/README.md#try-it) and Clang, a linker and Rust. The package client exercises ThinLTO. On Linux, if `ld.lld` is on `PATH`, it must be able to read the LLVM bitcode produced by your Clang. An “Unknown attribute kind” diagnostic includes the producer and reader versions. Select a compatible linker in `PATH` and rerun the harness. From the repository root, run the CPU harness below. It builds the Surface tools and the [Core clients’ prerequisites](../../core/tests/run.py) before executing each client in the [conformance table](../../core/spec/SPEC.md#cpu-conformance).

   ```sh
   report_dir=$(mktemp -d)
   python3 scripts/specs.py --cpu-conformance "$report_dir/cpu.json"
   ```

4. Check the exit code. The report records the revision, host, toolchains and every client's status, stdout and stderr. A failed client appears in the report with its command. A setup failure before the clients start can stop the harness before it writes a report. Keep the report for each target with the release evidence.
5. Run the [affected Core and reader checks](README.md#normal-commands) and exercise your application on the destination host. For a storage service, test journal recovery and concurrent commits across the upgrade. The [durable key-value study](../../benchmarks/studies/durable_kv/README.md) shows how to check those outcomes independently of timing.

A target run qualifies its recorded cases and toolchain. For a formal claim, identify the particular theorem, modeled operations and assumptions. Native code generation, foreign providers and the OS each have their own trust boundary. [Proof coverage](../../core/design/checked-declarations.md#check-proof-coverage)

### Replay selected CPU clients

Use IDs from the [CPU conformance table](../../core/spec/SPEC.md#cpu-conformance)
or the report to rerun a failing client with its build prerequisites.
For example, run the native debug and returned-index clients together.

```sh
python3 scripts/specs.py --client native-debug return-bounds
```

The command shows each exit code and prints the output of failed clients.
It leaves your report untouched. Run `--cpu-conformance` again for the
complete release report.

Both commands use the compiled [Reference reader](../../core/tests/integration/ReferenceCases.lean)
when a selected client requires it. To compare another build of the reader,
set `VIVE_TEST_REFERENCE_CASES` to its absolute path. For a release run, leave
the variable unset so the clients use the reader built from your checkout.
