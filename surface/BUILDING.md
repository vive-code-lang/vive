# Build and export Surface programs

Run these commands from the repository root. Surface checks source and lowers typed functions to Core declarations. Core checks their frames, executes the checked program in its reference interpreter and emits native C. From a checkout with the pinned toolchain installed, build the developer tools first. This includes the checked declarations query used by provider-bound inspection and edits, so the first query need not rebuild it during a guarded run.

```sh
./dev build
```

Use the [Core toolchain setup](../core/README.md#try-it) for the pinned Lean version and macOS deployment target. Native builds also require a system C compiler. See [Core native tools](../core/tools/native.md) for Core's own CLI and [the interface](CORE_INTERFACE.md#boundary-and-entry-paths) for the layer boundary.

## Choose the entry point

Use the [quick start](README.md#start-here) to check and run a program with fixed inputs. `build` binds the selected inputs during emission. For inputs supplied on each call, export the procedure below or build a shared library. Use `./surface/vive api FILE --entry NAME` to inspect one entry's declared interface and the [editing guide](EDITING.md) to change a checked body.

Choose the entry point according to where the function gets its signature.

| Source | Check from the repository root | Where the signature comes from |
| --- | --- | --- |
| A Surface `module` | `./surface/vive check FILE` | The module declares its public members and can infer private types. |
| A named package with Surface and Core implementations | `./vive package check DIRECTORY` | The package interface supplies the declared member; a typed public implementation can also supply its own signature. |
| A plain file mixing logical `fn` and physical `proc` | `core/.lake/build/bin/vive check FILE` | Authored headers/defaults; bounded private word holes may use explicit local physical caller types. |
| A `surface {` or `surface -> place {` body in a Core `proc` | `core/.lake/build/bin/vive check FILE` | The procedure's physical Core frame supplies parameter types and its fresh or retained result place. |
| A Surface `frame module`, or a `surface frame {` body in a Core file | `core/.lake/build/bin/vive check FILE` | The authored physical signature lists each place and the two exits. |

Value-oriented entries use the Lean expression parser and elaborator. Physical frame bodies lower named places and continuations directly to checked Core operations. The Core file and package loaders consume the declarations in memory. Use `emit-core-export` to inspect a callable entry as Core text. [Source and Core entry points](CORE_INTERFACE.md#boundary-and-entry-paths)

To keep a caller's frame when implementing its callee, copy the success and failure place sets into the Surface signature. In the [physical frame example](../core/tests/integration/source_forms/frame_places.vive), `split` publishes two words on success and just `low` on failure. Its caller uses `invoke split(out, low, high) -> accepted, missing;` to branch on the actual exit. `take_payload<T>` demonstrates the same convention for a generic owning input. Check, run and inspect it from the repository root:

```sh
core/.lake/build/bin/vive check core/tests/integration/source_forms/frame_places.vive
core/.lake/build/bin/vive run core/tests/integration/source_forms/frame_places.vive tagged 32
core/.lake/build/bin/nativeC export core/tests/integration/source_forms/frame_places.vive tagged vive_tagged
```

The reference call returns 2. Use the [physical frame reference](spec/SPEC.md#physical-frame-procedures) for the return syntax and ownership rules.

A successful guard can prove later arithmetic safe. In `count <= (capacity - start) / stride`, the subtraction and division can refuse. When the comparison succeeds, `start + count * stride` fits in `capacity`. Write the checked operations directly. The compiler carries that proof through immutable bindings and invalidates it when the count changes. Use `+%`, `-%` and `*%` for arithmetic whose intended result wraps. When comparing translations, inspect the emitted worker *and its callers* to see whether the branch ordering, fast exit or arithmetic changed after inlining. [File procedure reference](../core/spec/SPEC.md#file-authored-procedures) · [Production lift study](../benchmarks/studies/core/surface_lift/README.md)

An ordinary value module can also declare a physical `proc` and call it in expressions when every input is a live word or view and the only output is one fresh word on success. The module can declare the full unsigned `Word` domain explicitly. General procedures with several outputs, type parameters, or returned loans belong in a frame module, where `invoke` binds physical places and both continuations. Both module forms work as Surface package inputs. [Mixed-call and package examples](../core/tests/integration/source_forms/frame_places.py)

## Call the frontend from a tool

`surfaceCompiler request` reads one JSON object on stdin. `surfaceCompiler serve` accepts one object per line, writes one response per line and exits when stdin closes. Each request carries its own source path and options. Python tools can reuse the bundled client from the repository root.

```python
from surface.tools.native_frontend import request

api = request("api", path="surface/spec/examples/sum.vive", entry="sum_to")
```

Both command-line and machine requests use the same driver. The client returns the `result` object or raises a diagnostic with its original code and location. [Request protocol](../core/Vive/Surface/Driver/Protocol.lean) · [Tool client](tools/native_frontend.py)

## Export runtime inputs

Use the [package driver](../core/design/packages.md#mix-surface-and-core-procedures) when your application mixes Surface and Core. It resolves the imports, admits the linked workers and builds one native library. You can also run the same package in Core Reference and inspect a procedure’s checked SSA by its logical name.

```sh
./surface/vive emit-core-export surface/spec/examples/sum.vive --entry sum_to --output /tmp/sum.vive
core/.lake/build/bin/nativeC export /tmp/sum.vive surface_export vive_sum_to > /tmp/sum.c
```

The scalar pointer ABI takes one `uint64_t` per parameter and a writable result pointer. True publishes the result; false is a trap and leaves it untouched. A successful Bool false returns true with result zero. The [direct export interface](CORE_INTERFACE.md#direct-runtime-scalar-export) defines outcome transport and caller obligations. `--export-name` selects the Core procedure name; the C symbol is chosen separately.

The default `--calls inline` expands small calls and switches to shared frames for recursive or large call graphs. Use `--calls shared` to emit each reachable helper once. `--calls auto` can also expand single-use leaves in a large acyclic graph. All three strategies use the same checked signatures. See [call sharing](CALL_SHARING.md) for the selection rules and historical native measurements.

Imports resolve inside the entry directory. Loading visits a shared file once and checks its declared name on every incoming edge. Import cycles and paths that escape the entry directory are invalid. There is no file count, import depth or lexical size limit. A recursive call between functions is independent of the import-cycle rule.

## Compose resource and value modules

Each procedure's signature determines how a call uses its arguments. Signed values, records, count loops, byte and word inputs, and finalized opaque owners can coexist in a module and across imports. A provider-backed module still needs the checked Core library that defines its operations. A prototype can only bind an opaque owner in its defining module.

The [composition example](tests/modules/composition/entry.vive) imports a [box library](tests/modules/composition/boxes.vive) and calls it with a byte window, a read-only box, an editable box and a count. Its scalar entry transfers two boxes to a helper. Try both routes from the repository root.

```sh
dir=surface/tests/modules/composition
surface/vive run "$dir/entry.vive" --core-library "$dir/provider.vive" --entry consume --inputs '[12]'
surface/vive emit-core-export "$dir/entry.vive" --core-library "$dir/provider.vive" --entry compute --output /tmp/compute.vive
```

Use `view` to read a retained owner, `edit` to change it or `take` to transfer it. Owner arguments must refer to distinct live duties. When several move together they must be the innermost live duties. The parameter order determines how the callee acquires them. Each continuing branch and each loop back edge must agree on the duties that remain live. A helper may allocate internally, including in a loop. It remains responsible for its own cleanup.

A sum can own resources in some or all of its alternatives. In the example, `throughPair` calls an imported alias that packs two boxes and a signed value into `Pair`. It forwards the result to a taking argument. Until the last argument finishes, the caller owns the temporary and must unwind it on failure. The callee can match and consume its active fields or transfer the entire value to another procedure. Source can construct its own alternatives from live owners. Only a provider can create its opaque stored variants.

Records and sums can contain each other when their by-value layout is acyclic. See [nested map outcomes](tests/modules/composition/removal.vive) for a record that holds a `Result` whose success value is a named sum. A copyable sum uses a tag followed by its active payload and zero padding.

The same ownership rules apply to records. `throughBatch` builds nested records containing two owners after a signed field. `settleBatch` reads the scalar metadata, then unpacks both owners. A public record exposes public field types. An owning record crosses a Surface function boundary by transfer and has no word-only native entry.

With `using keep` or `using replace`, a propagated error closes the marked owners in reverse order. Each owner retains its own choice of error policy. The caller still closes its owners explicitly on success. Modeled arithmetic and range failures also unwind local finalizers. A borrowed input stays live on both exits. Selecting a callback or host grant remains a separate Core or native host decision.

A [resident lookup](tests/modules/composition/resident.vive) lends a field of an opaque owner for the success arm of a match. The [lookup provider](tests/modules/composition/resident-provider.vive) accepts two query values as independent read-only references. The borrowed result is tied to the map. A nested loan keeps its own parent. A loop transfer releases loans opened inside that loop and preserves surrounding loans. A return copies its result and releases the loans before publication. Editing the borrowed parent or moving a resident out of its arm is invalid.

## Build a callable Linux library

```sh
./surface/vive build-lib surface/tests/build/library/words.vive --entry run --output /tmp/vive-word-library
./surface/vive build-lib surface/tests/build/library-group/plain.vive --entries increase flip choose at --output /tmp/vive-group
```

Choose new output destinations with existing parents. The single-entry bundle includes `libvive.so`, `vive_entry.h`, `api.json`, license/notices and a manifest. Groups package one to eight public entries, with `vive.h`, per-entry headers/APIs and ordered manifest mappings. Compile against the generated headers: the value ABI returns a struct with `ok` and result words; read payloads only when `ok` is true. An ordinary Source error remains distinct from a trap.

For a single entry, `--export-name` changes the C symbol/header. `--calls shared`, `--opt s` and optional `--link-layout compact` select supported lowering, optimization and ELF packaging choices. Consult the independent [library](tests/build/library/README.md), [group](tests/build/library-group/README.md), [compact layout](tests/build/compact-layout/README.md) and [provider](tests/build/library-provider/README.md) qualifications for exact admitted profiles and receipts.

## Check a Core provider

```sh
./surface/vive check surface/tests/libraries/multi-output/program.vive \
  --core-library surface/tests/libraries/multi-output/provider.vive
```

The compiled frontend reads the provider’s public declaration interface and checks its Surface bindings. To admit the generated client and its actual calls, export it and run the Core checker. See the [provider qualification](tests/libraries/multi-output/admission/CANDIDATE.md) and [independent test plan](TESTING.md) before extending a connector.
