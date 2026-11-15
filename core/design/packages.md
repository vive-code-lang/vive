# Compiling Core packages

Use packages to separate checked library interfaces from native build products. Start with the example below, then inspect the published contract and cache behavior before diagnosing a rebuild. Package timing and memory have a separate finite [qualification](../../benchmarks/results/2026-11-14-linear-compiler/README.md#packages-and-rebuilds).

## Build two clients of one library

From the repository root, run the following commands. The example has a byte reader, two independently admitted clients and an application that exports both clients.

```sh
./dev build
./vive package check core/tests/integration/packages/application
./vive package build core/tests/integration/packages/application -o /tmp/libreaders.so
./vive package build core/tests/integration/packages/application --thinlto --emit-dir /tmp/readers-c -o /tmp/libreaders-lto.so
./vive package interface core/tests/integration/packages/wire
./vive package pack core/tests/integration/packages/wire -o /tmp/wire.vpkg
```

The Core executable also accepts `vive package`. A build reports which procedures it checked, which frame proofs it reused, which native units it optimized and compiled, and which bodies it imported. `--emit-dir` writes generated C, a symbol index and byte-access remarks in `bounds.json`. Each remark identifies the original source location and whether the ordinary worker proved the access. `--profile dev` skips body imports and the more expensive Core passes and uses Clang at `-O0`. The release profile uses `-O3`. `--thinlto` lets Clang optimize across object boundaries. Build products default to `.vive-build/` beside the manifest. Shared libraries export the requested C entries. `--kind static` produces a native archive. Admission, planning and emission reuse compiler processes; independent operations may run concurrently. Cache hits start no Core process.

## Declare dependencies and exports

```toml
[package]
name = "reader"
version = "1"
sources = ["client.vive"]

[dependencies]
wire = { path = "../wire", version = "1" }

[exports]
guarded_read = "vive_guarded_read"
```

Core source imports resolve relative to their defining file. Manifest dependencies supply their public declarations. Private functions have module-qualified identities. Each package retains the origin of its nominals, methods and host providers. Public Core declarations must be unambiguous in a linked graph. The resolver diagnoses conflicting identities and package dependency cycles.

A dependency may specify an exact Git `revision` and a list of `features`. A `[features.NAME]` table adds source roots and can select provider files under `providers`. The top-level `[providers]` supplies defaults. `vive package lock DIR` records identities, paths, features, choices and Git revisions. `--locked` checks those selections and revisions. Editable packages use the working-tree files. The resolver accepts local paths and compiled package archives.

The final host supplies foreign and assembly grants with `[native].trust`. Use a module origin such as `wire@1/provider.vive` or `asm:wire@1/instructions.vive`. A compiled worker carries the grants its reachable providers require. Pass native provider objects with `--provider-object FILE`.

## What a library publishes

| Information | Use |
| --- | --- |
| Types, entry and exit occupancy, returned-loan origins, grants, method bindings and generic requirements | Core admits calls and type applications. Callers also receive refusal freedom, fault and worker restrictions, and any scalar read-only permission needed to admit an actual. |
| Formal-position memory effects on success, refusal and the prefix before an exit | The optimizer can preserve facts across a call. Missing optional summaries use conservative effects. |
| Checked instructions and frame metadata | The linker instantiates generics and can import a body when the caller benefits. |
| Native objects | Opaque calls preserve the published write-backs, status and cleanup protocol. |

To use a compiled package, replace `path = "../wire"` with `artifact = "../wire.vpkg"`. A package contains an interface, a separate optimization index, checked definitions and target-specific objects. `pack --body NAME` also publishes a selected concrete body. `pack --body '*'` publishes every available body. `--no-summaries` omits optional effects. The interface and native objects are trusted outputs of the producing compiler. Source and editable VIR go through source admission. A bodyless worker needs an object for the selected target configuration.

A worker can publish an exact read in its optional effects. It identifies the input byte view, fresh result, index and byte layout of a checked accessor. A caller with that fact can issue the same fallible load and use its own bounds proofs. Changing the byte layout rebuilds callers that embedded the read. Ordinary native calls retain their success and refusal paths when the summary is absent or the accessor has other effects. Window preflight takes place before either callee exit.

The `package interface` command reports checked nominal receiver bounds under the public method’s parameter names. An exact binding to a private procedure has a null target in this view. Package artifacts retain the symbols needed for linking. When a selected implementation changes its declared bounds or inferred resource duties, the next check revalidates dependent packages.

## What the compiler reuses

1. Independent packages at the same dependency depth check in parallel. Callers receive checked permissions, type templates and any definitions needed for compile-time evaluation.
2. All requested exports share one concrete instantiation pass. The linker follows a thin index of calls, bindings and resident callbacks to load reachable bodies. A concrete generic worker's identity includes its definition, type arguments, nominal origins and selected providers.
3. Recursive effects reach a fixed point over formal positions. A recursive procedure may diverge while its successful and refused paths retain different effects. When a caller proves sufficient space for a callee's byte access, the compiler can import the leaf, reconnect both continuations and check the composed frame. The ordinary bounds optimizer proves the access again before removing its check.
4. Each public worker owns an object. A private helper used by one concrete caller joins that caller's object, transitively, with C internal linkage. Repeated calls from the same procedure and self-recursion keep that ownership. A second caller, an explicit export, or a reference from a reachable prebuilt object gives the worker its own linkable definition. Calls within an object use the local typed convention. Calls between objects pass addresses of checked frame slots and any required bank rows. C host wrappers keep their entry checks. Clang compiles independent units in parallel.

When packing a library, placement also accounts for callers elsewhere in the defining package. Two archives that reach different public entries of the same dependency must agree on their common objects. Helpers called by an open generic or selected through a method binding retain separate symbols in the archive because downstream instantiations can supply additional callers. A final source build can use its concrete instances to resolve ownership.

The cache defaults to `$XDG_CACHE_HOME/vive/packages` or `~/.cache/vive/packages`. `--cache DIR` selects another location. File identity and change timestamps identify sources to revisit. Within an edited package, the compiler compares resolved procedure inputs, referenced nominals and callee frame facts. It can reuse occupancy and unwind results with current diagnostic locations. The link records the definitions it consumed. Editing a grouped helper rebuilds its owner's object. Editing a shared worker can rebuild just that worker. An edit to an imported body can also invalidate the caller that used it. A change confined to optional callee effects refreshes the affected callers’ summaries from checked graphs.

Compiler identity, target, flags, runtime inputs and provider objects participate in native cache selection. Concurrent project builds use SQLite snapshots. A successful build publishes its entries atomically and retries if another build changed a consumed entry. A no-op build can validate an existing output with a file stat. Keep caches, objects and archives outside Git.

Run `make test-core-packages` for integration coverage. The compiler export study measures command latency, rebuild counts, process memory, native runtime and binary size. [Package study](../../benchmarks/studies/core/compiler_exports/README.md)
