# Scalar Result returns, forwarding and matching

This corpus was frozen at `5358380` before the Surface implementation. `returned.vive` specifies eleven small functions; the independent Python oracle imports no compiler and does not read generated code. Its 131 inputs distinguish ordinary `Ok`/`Err` values from traps, both payload domains, boolean payloads, invalid caller inputs, early loop returns, helper traps, and zero-argument entries.

The implemented bounded slice admits `Result[Scalar, Scalar]` return contracts, direct `return Ok(value)` / `return Err(value)`, identical-contract forwarding, copyable scalar-payload Result locals and exhaustive matching. Both alternatives are normal returns. The callable experiment transports a tag (`0` for `Ok`, `1` for `Err`) and one word payload through existing Core named outputs. A trap publishes neither output. Existing single-scalar exports retain their ABI.

This does not yet implement general sums, Result parameters, Result expressions outside complete bindings/assignments/returns/matches, general pattern matching, propagation, nested/resource payloads or automatic cleanup. It does not choose a production representation. The existing hand-authored [Core control](../outcomes/README.md) remains separate prerequisite evidence.

```sh
./surface/vive check surface/tests/results/returned.vive
./surface/vive api surface/tests/results/returned.vive --entry narrow
./surface/vive emit-core-export surface/tests/results/returned.vive --entry route --output /tmp/route.vive
python3 surface/tests/results/replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/results --report /tmp/results.json
```

Build Core's pinned `vive` and `nativeC` tools first. The replay requires every stage: Surface CLI, Core admission, named-output reference execution and native O0/O2/ASan+UBSan. It runs both inline and shared calls, checks separate output sentinels on traps, detects an admitted wrong-tag mutation and follows a changed Surface payload through native execution. Detailed observations and generated Core/maps/C remain in the selected artifacts/report paths. Standalone Surface `run`/`build` still accept only scalar entries.

The [verified run summary](../../../docs/spec/results/surface-results.json) records both compiler runs and the existing scalar regressions. Detailed replay reports are kept with their generated artifacts; the summary does not replace the required integration run.

## Forwarding corpus

`forwarded.vive` and `forwarding_oracle.py`, frozen at `214d826` before implementation, specify 167 independent inputs for `return helper(args);` when caller and callee have identical scalar `Result` contracts. Cases cover direct and transitive forwarding, mixed constructor/forwarding branches, loop exits, zero-argument helpers, both Boolean payload positions, two ordered scalar arguments, argument traps and callee traps. An invalid caller input must still trap even when the selected helper branch would return an ordinary error without reading that input. The oracle neither imports the compiler nor reads generated code.

```sh
./surface/vive check surface/tests/results/forwarded.vive
./surface/vive emit-core-export surface/tests/results/forwarded.vive --entry chain --calls shared --output /tmp/chain.vive
python3 surface/tests/results/replay.py --suite forwarded --cc clang --lake /path/to/pinned/lake --artifacts /tmp/forwarded --report /tmp/forwarded.json
```

The [forwarding run summary](../../../docs/spec/results/surface-forwarding.json) records Clang and GCC runs, each with 334 reference and 1,002 native observations, plus mutation/edit controls. Source-contract tests reject mismatched nominal payloads, arity/type errors, recursion, excess depth, incomplete returns and Result calls in unsupported positions. The combined operation/cleanup policy cases in the [resource corpus](../resources/README.md) remain a separate future connector.

## Matching corpus

`matched.vive` and `matching_oracle.py`, frozen at `ac5355c` before implementation, define 225 callable inputs and 16 standalone scalar cases for exhaustive `match helper(args) { Ok(value) => { ... } Err(error) => { ... } }`. They cover recovery and remapping, selected-arm/argument/callee traps, fallthrough assignment, nesting, loops, Boolean payloads, discarded scalar payloads and a scalar-returning client. Expectations import no compiler and read no generated source.

```sh
./surface/vive check surface/tests/results/matched.vive
./surface/vive emit-core-export surface/tests/results/matched.vive --entry recover --calls shared --output /tmp/recover.vive
python3 surface/tests/results/replay.py --suite matched --cc clang --lake /path/to/pinned/lake --artifacts /tmp/matched --report /tmp/matched.json
```

Both alternatives are required exactly once, in either order. Each payload binding belongs to its arm; `_` discards a scalar payload. Traps bypass both arms. Matching may return a scalar or a Result, assign outer scalar bindings, or use the enclosing loop's break/continue. The later local-composition extension supports matching stored Results; resource payloads remain unsupported. The replay additionally compiles the scalar client through standalone System Core/reference/native output, using the existing independent decoder.

The [matching run summary](../../../docs/spec/results/surface-matching.json) records the compiler runs and their exact source bases; it does not relabel the earlier constructor, forwarding or resource evidence.

## Local composition corpus

`locals.vive` and `local_oracle.py`, frozen at `8bcdd07`, specify 225 callable inputs and 16 standalone cases before implementation. They specify Result bindings inferred from a helper call or copied Result, explicitly annotated constructors, same-contract assignment and self-assignment, returning and repeatedly matching locals, lexical shadowing, loop updates and independent arm-payload snapshots. Both alternatives can contain zero. Scalar payload Results are copyable values; copying must not alias the source binding. The deferred fixture retains one pure outcome while evaluating another; it does not acquire a resource or establish generated cleanup.

The compiler accepts this bounded corpus, preserving the existing tag/payload export boundary and rejecting mismatched nominal payloads and unsupported Result parameters/nesting. The full-flow replay requires both call strategies through Core reference and native O0/O2/sanitizers. It also detects admitted wrong-tag, lost-copy, lost-arm-snapshot and zero-as-success mutations. Unannotated constructors without a declared Result context must not invent the missing alternative's type. General structured errors and resource cleanup remain subsequent steps.

```sh
./surface/vive check surface/tests/results/locals.vive
python3 surface/tests/results/replay.py --suite locals --cc clang --lake /path/to/pinned/lake --artifacts /tmp/locals --report /tmp/locals.json
```

The [local-composition summary](../../../docs/spec/results/surface-locals.json) records Clang and GCC checks of the frozen cases and earlier scalar/Result regressions. `local_holdouts.vive` / `local_holdouts.json` add nine literal cases after implementation review, checking cross-variant arm mutation and disjoint success/error domains. These later cases are explicitly separate from the preimplementation freeze; replay them with `--suite locals --holdouts-only`.
