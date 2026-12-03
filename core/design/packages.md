# Compiling Core packages

Use packages to separate checked library interfaces from native build products. Start with the example below, then inspect the published contract and cache behavior before diagnosing a rebuild. Package timing and memory have a separate finite [qualification](../../benchmarks/results/2026-11-14-linear-compiler/README.md#packages-and-rebuilds).

## Build and run an application

A manifest can publish a library, native programs and tests from the same admitted graph. For example, put this in `vive.toml`.

```toml
[package]
name = "calculator"
version = "1"

[dependencies]
std = { modules = ["ascii"] }

[bin]
answer = "answer"

[test]
decimal = "decimal"
```

Put the following in `lib.vive`, the default source file.

```text
places: word

fn answer() -> status
  ascii_decimal "42" 255 status ?

fn decimal()
  status = answer()?
  guard status == 42
```

From the repository root, run these commands with the directory of the example.

```sh
./vive deps DIR
./vive lock DIR
./vive check DIR --locked
./vive build DIR
./vive test DIR
./vive run DIR --bin answer
```

The test exits zero. Running `answer` exits 42. Each target names a public procedure, optionally qualified by its logical module. It takes no inputs. Normal completion with no result exits zero. A single result word supplies an exit code from 0 through 255. Refusal and larger values exit 1.

- `build` builds the declared programs and library. Choose `--bin NAME` for one program or `--kind static` or `--kind shared` for the library. A program defaults to `.vive-build/NAME`. Use `-o FILE` for a single target.
- `run` builds the sole program or the one selected with `--bin NAME` and replaces the driver process. Place program arguments after `--`. The program inherits the current directory, environment and standard streams.
- `test` builds and runs every test in its own process. A nonzero exit makes the command fail. Choose `--test NAME` to run one test. Products go in `.vive-build/tests`.
- `deps` prints the dependency graph with the same revisions, features and providers recorded by `lock`. The `std` dependency uses installed modules from `core/std`. Dependencies can request different standard modules. Their union is admitted once, including imports. Use the public names directly from Core files in the package.
- `--debug` selects the development profile with debug information. `--debug-info` keeps the selected optimization level. `--sanitize address,undefined` instruments compiled code and adds debug information. On macOS the driver publishes a matching dSYM for a dynamic library or program.

The directory can be omitted when the current directory contains `vive.toml`. The commands are also available under `vive package`. Passing `--entry MODULE.MEMBER` to `run` selects Core Reference with the existing `--inputs` interface.

## Build two clients of one library

From the repository root, run the following commands. The example has a byte reader, two independently admitted clients and an application that exports both clients.

```sh
./dev build
./vive package check core/tests/integration/packages/application
./vive package build core/tests/integration/packages/application --kind static -o /tmp/libreaders.a --header /tmp/readers.h
./vive package build core/tests/integration/packages/application --thinlto --emit-dir /tmp/readers-c -o /tmp/libreaders-lto.so
./vive package interface core/tests/integration/packages/wire
./vive package pack core/tests/integration/packages/wire -o /tmp/wire.vpkg
```

Include `readers.h` in the C client that links the library. `--header FILE` collects the declarations of the host entries selected by `[exports]` from their checked wrappers. It works for static and shared libraries and source or packaged dependencies. A build can restore the header from the same cached result as the library, including when you first request it after a build. [C client](../tests/integration/packages/check.py)

On macOS a shared library carries the install name `@rpath/<output filename>`. When linking a client to a library beside the executable, pass `-Wl,-rpath,@loader_path` to Clang. Both files can then move together. To set a different install name, pass `--ldflag=-Wl,-install_name,NAME` to `vive package build`.

The Core executable also accepts `vive package`. A build reports which procedures it checked, which frame proofs it reused, which native units it optimized and compiled, and which bodies it imported. `--emit-dir` writes generated C, a symbol index and byte-access remarks in `bounds.json`. Each remark identifies the original source location and whether the ordinary worker proved the access. `--profile dev` skips body imports and the more expensive Core passes and uses Clang at `-O0`. The release profile uses `-O3`. `--thinlto` lets Clang optimize across object boundaries. Build products default to `.vive-build/` beside the manifest. Shared libraries export the requested C entries. `--kind static` produces a native archive. Admission, planning and emission reuse compiler processes; independent operations may run concurrently. Cache hits start no Core process.

For a host build that owns compilation and linking, run `vive package emit PROJECT -o DIR`. It emits the manifest exports in `package.h` and a C file per planned unit without invoking a C compiler. The JSON report lists the input paths in `sources`, the generated filenames in `units` and any required runtime C filenames in `runtime`. Compile the listed files with the runtime include directory and supply the project's foreign providers. The unit paths follow the linkage symbols and unchanged files keep their timestamps. Use the report to select files because a previous plan may have left unused units in the directory. A reachable worker available only as a prebuilt object cannot be emitted.

A release build can place a checked loop helper and its dependencies in the caller's native object. Clang can then specialize the calls without crossing the object ABI on each iteration. This includes strict floating-point helpers. The import keeps evaluation at the original call site. These copies share a growth budget based on the original loop callers' instruction count. The worker remains independently linkable. Direct calls inside a loop get first choice of the budget, followed by their callees. Each imported definition carries its local workers. It can still call shared workers separately. Cold or opaque bodies and groups too large for the remaining budget keep ordinary calls. `imported_bodies` lists the included definitions. An edit that changes generated code also rebuilds the object using the copy. The [motion study](../../benchmarks/studies/core/compiler_exports/README.md#independent-packages) compares this tradeoff with whole-source and ThinLTO compilation.

## Declare dependencies and exports

### Mix Surface and Core procedures

A named module can contain both languages. Put the shared declarations in one optional interface and list each implementation file under its language. The [packet reader](../tests/integration/packages/mixed/vive.toml) has an authored Core caller, a Surface policy, and a Core byte reader.

```toml
[[module]]
name = "packet"
interface = "interface.vive"
surface = ["policy.vive"]
core = ["reader.vive", "client.vive"]

[exports]
"packet.accept" = "vive_packet_accept"
```

The manifest selects the files, and the Lean package frontend resolves their shared declarations and constructs the physical frames. It passes Surface bodies to the same elaborator and lowerer used by standalone modules. [Package source admission](../Vive/Surface/Package/Sources.lean) · [Surface elaboration](../Vive/Surface/Elaboration.lean)

An interface declares `pub valid(view input:Bytes, index:Word) -> Bool;`. Its Surface implementation starts with `implements valid(input, index) {`. Its [Core implementation](../tests/integration/packages/mixed/policy-core.vive) starts with `implements valid in input index answer?`. Select exactly one implementation. Both the Surface call `valid(input, index)` and the Core call `call packet.valid input index answer ?` keep their spelling. Without an interface file, an explicitly typed public Surface definition supplies its own signature. Ordinary Core procedures remain available through their qualified module names. An interface member without `pub` is callable inside its module. `[exports]` selects the C entry points separately.

A returned `Result.Err` normally uses the success continuation and carries a tag and payload. For a Core procedure that already returns its constructor payloads on different exits, write their meaning in the interface.

```text
sum Read { Found(Word), Short }
read(view input:Bytes, index:Word) -> Read
    exits ok(value) = Found(value), err() = Short;
```

A split-exit Surface body must prove it produces one of the declared constructors. An immediate `match` branches to the two Core successors. A stored result keeps its tag and payload. A checked failure that can reach a third outcome is diagnosed. A generated task worker can use the same split call when Surface can establish the purity of the loaded computation.

An authored Core value that promises a domain or Boolean must prove that range, for example by branching before committing the fresh result. Native host exports and `package run` check raw inputs against that same range before entering the procedure. An invalid input leaves output pointers and writable views untouched. A nominal type keeps its defining package and module when an importer gives it another name.

Passing a borrowed descriptor preserves the backing storage. A Surface call can pass a checked `Words` subview to a shared parameter. An invalid window refuses before the call. A valid window stays borrowed across the call and is released on either exit. The ordinary Core frame tracks success and refusal occupancy, owner duties and returned-loan origins. Surface can use the types and operations its checker admits.

Run the example from the repository root. The first command executes the package through Core Reference. Supplying an object-only dependency to Reference requires rebuilding or packing its checked bodies. Native clients can link the object directly.

```sh
./vive package run core/tests/integration/packages/mixed --entry packet.accept --inputs hex:01000000 0
./vive package inspect core/tests/integration/packages/mixed --entry packet.valid
./vive package interface core/tests/integration/packages/mixed
./vive package build core/tests/integration/packages/mixed
```

The [paired implementation test](../tests/integration/packages/mixed_check.py) swaps the policy’s language without editing either caller. The [independent semantics test](../tests/integration/packages/mixed_oracle.py) also exercises the stdlib UTF-8 validator, returned outcomes, raw host inputs, generated workers, record leaves, mutable views, nominal domains, effects, loans and the one-head history client.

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

## Pin a public promise

Run `./vive package contract path/to/lib --entry module.read` to see what a caller can rely on. Omit `--entry` for the full set. To keep a promise across implementation changes, save the fields you want to enforce in `api.json` and add `contract = "api.json"` under `[package]` in `vive.toml`. For example, an author of a generic reader could commit this.

```json
{"module.read": {"requires": [], "ensures": ["isolated", "workerSafe"]}}
```

A new requirement on the type parameter now breaks admission even if no current client uses that specialization. Removing a requirement or adding a guarantee is fine. `readOnly` lists scalar positions the caller may pass without write access. `bankWrites`, `trust` and `effects` give upper bounds. An unknown effect cannot satisfy an empty bound. `frame` pins the input slots, borrow origins, success and refusal obligations, and logical call conventions. A self-contained numeric scheme has a logical signature and inferred [domain requirements](../../surface/design/package-numeric-schemes.md). A new implementation may relax those bounds. Instantiation still checks the concrete type.

Omitted members and fields keep their inferred behavior. The editor and compiler validate the same promises. Changing only the contract invalidates that package’s admission. Run `package contract` to inspect a proposed API change even while it disagrees with the old file. The command still enforces dependencies’ contracts. Ordinary calls and object-only imports use the producer’s actual admitted properties. No optimizer fact is a public guarantee.

## What a library publishes

| Information | Use |
| --- | --- |
| Types, entry and exit occupancy, returned-loan origins, grants, method bindings and generic requirements | Core admits calls and type applications. Callers also receive refusal freedom, fault and worker restrictions, and any scalar read-only permission needed to admit an actual. |
| Formal-position memory effects on success, refusal and the prefix before an exit | The optimizer can preserve facts across a call. Missing optional summaries use conservative effects. |
| Checked instructions and frame metadata | The linker instantiates generics and can import a body when the caller benefits. |
| Native objects | Opaque calls preserve the published write-backs, status and cleanup protocol. |

To use a compiled package, replace `path = "../wire"` with `artifact = "../wire.vpkg"`. A package contains an interface, a separate optimization index, checked definitions and target-specific objects. `pack --body NAME` also publishes a selected concrete body. `pack --body '*'` publishes every available body. `--no-summaries` omits optional effects. The interface and native objects are trusted outputs of the producing compiler. Source and editable VIR go through source admission. A bodyless worker needs an object for the selected target configuration.

A worker can publish an exact read in its optional effects. It identifies the input byte view, fresh result, index and byte layout of a checked accessor. A caller with that fact can issue the same fallible load and use its own bounds proofs. Changing the byte layout rebuilds callers that embedded the read. Ordinary native calls retain their success and refusal paths when the summary is absent or the accessor has other effects. Window preflight takes place before either callee exit.

A helper can also establish that a returned index leaves room for a field in a particular view. For example, this check covers both reads in the caller.

```vive
proc locate in data:bytes i:word at?:word ok = at err =
  locals n:word
  bytes.len n data
  le i n ?
  sub n n i
  le 4 n ?
  set at i
  return ok
end

proc pair in data:bytes i:word out?:word ok = out err =
  locals at:word first:word
  call locate data i at ?
  bytes.read first data at u32le ?
  bytes.load out data at ?
  add out first out
  return ok
end
```

Core checks every success and refusal separately. It publishes each fact with the concrete worker symbol, view and index positions, and covered width. An ordinary call can use the fact through copies and subsequent reads. A join keeps the width common to both paths. Replacing the descriptor or index discards the affected fact. A call with window arguments cannot export this fact because preflight may fail before the callee runs and the caller regains the parent descriptor. An object-only dependency can publish the same optional facts. Missing facts leave the caller's own checks in place. [Package example and edit checks](../tests/integration/packages/returned_indices.py)

The `package interface` command reports checked nominal receiver bounds under the public method’s parameter names. An exact binding to a private procedure has a null target in this view. Package artifacts retain the symbols needed for linking. When a selected implementation changes its declared bounds or inferred resource duties, the next check revalidates dependent packages.

## What the compiler reuses

Admission indexes each package's declarations once. A caller starts with direct dependencies, the types and definitions their interfaces require, and any providers it used previously. An opaque worker's internal calls stay with its producer. Lean reports resolved calls, type arguments and unsuccessful lookups so a new declaration, ambiguous module name or more specific implementation can invalidate the affected caller. Shared source vocabulary, repeated archive declarations and compile-time evaluation can still require broader imports. [Scoped dependency queries](../tools/packages/dependencies.py) · [Edit tests](../tests/integration/packages/scoped_imports.py)

1. Independent packages at the same dependency depth check in parallel. Callers receive checked permissions, type templates and any definitions needed for compile-time evaluation.
2. All requested exports share one concrete instantiation pass. The linker follows a thin index of calls, bindings and resident callbacks to load reachable bodies. A concrete generic worker's identity includes its definition, type arguments, nominal origins and selected providers.
3. Recursive effects reach a fixed point over formal positions. A recursive procedure may diverge while its successful and refused paths retain different effects. When a caller proves sufficient space for a callee's byte access, the compiler can import the leaf, reconnect both continuations and check the composed frame. The ordinary bounds optimizer proves the access again before removing its check.
4. In library builds, each public worker owns an object. A release executable may also internalize public procedures whose callers are all known. Its entry point and symbols referenced from precompiled objects remain linkable. A private helper used by one concrete caller joins that caller's object, transitively, with C internal linkage. Repeated calls from the same procedure and self-recursion keep that ownership. A second caller, an explicit export, or a reference from a reachable prebuilt object gives the worker its own linkable definition. Calls within an object use the local typed convention. Calls between objects pass addresses of checked frame slots and any required bank rows. When the whole executable is visible and no worker uses saved state, calls omit the scheduler banks. In an open worker, a move carries bank metadata for an allocation identity or a possible saved word. C host wrappers keep their entry checks. Clang compiles independent units in parallel.

When packing a library, placement also accounts for callers elsewhere in the defining package. Two archives that reach different public entries of the same dependency must agree on their common objects. Helpers called by an open generic or selected through a method binding retain separate symbols in the archive because downstream instantiations can supply additional callers. A final source build can use its concrete instances to resolve ownership.

The cache defaults to `$XDG_CACHE_HOME/vive/packages` or `~/.cache/vive/packages`. `--cache DIR` selects another location. File identity and change timestamps identify sources to revisit. Within an edited package, the compiler compares resolved procedure inputs, referenced nominals and callee frame facts. It can reuse occupancy and unwind results with current diagnostic locations. The link records the definitions it consumed. Editing a grouped helper rebuilds its owner's object. Editing a shared worker can rebuild just that worker. An edit to an imported body can also invalidate the caller that used it. A change confined to optional callee effects refreshes the affected callers’ summaries from checked graphs.

The build reports `planned` for regenerated recipes, `optimized` for recipes rendered to C and `objects` for C units compiled. When placement is unchanged, Core reopens the edited workers and their callees. Each object records the bodies it uses, the workers it calls across an object boundary and the sizes of loop helpers it considered. A change to a worker's calling convention or effects reaches its callers. A smaller helper can qualify for a previously declined import. Changes to the concrete call graph, provider selection or saved banks can require global placement. Debug builds also track each checked body's source locations.

Compiler identity, target, flags, runtime inputs and provider objects participate in native cache selection. Concurrent project builds use SQLite snapshots. A successful build publishes its entries atomically and retries if another build changed a consumed entry. A no-op build can validate an existing output with a file stat. Keep caches, objects and archives outside Git.

Run `make test-core-packages` for integration coverage. The compiler export study measures command latency, rebuild counts, process memory, native runtime and binary size. [Package study](../../benchmarks/studies/core/compiler_exports/README.md)
