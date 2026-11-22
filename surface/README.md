# Vive Surface

Surface lowers value functions and typed procedures into checked Core. Use a value function for a calculation or a named outcome. Use `fn` when a caller needs to lend, edit, consume or receive several places. Both forms work in source modules and packages. Shahzad's team owns Surface and Jeff's team owns Core.

## Start here

The build driver uses Python 3.11+ and the [pinned Lean toolchain](../core/README.md#try-it). Run these commands from the repository root.

```sh
./dev build
./surface/vive check surface/spec/examples/sum.vive
./surface/vive api surface/spec/examples/sum.vive
./surface/vive run surface/spec/examples/sum.vive --entry sum_to --inputs '[20]'
./surface/vive build surface/spec/examples/sum.vive --entry sum_to --inputs '[20]' --output /tmp/vive-sum
/tmp/vive-sum
```

The example returns 210. The CLI runs the compiled Lean frontend from `core/.lake/build/bin/surfaceCompiler`. These examples bind the input during emission. `build` also uses a system C compiler. For runtime inputs and native callable libraries, see the [build and export guide](BUILDING.md).

For short native programs, try the [ten Benchmarks Game examples](../examples/benchmarks-game/README.md). For a complete application, build the [durable key-value server](../examples/durable-kv/README.md).

```sh
./vive check examples/durable-kv/service
./vive build examples/durable-kv/service --bin kv -o /tmp/kv
```

The guide includes a client and explains how to stop the server. With a project directory the root `./vive` runs the [package commands](../core/design/packages.md). With a standalone file the root launcher selects the separate numeric prototype. See the [CPU profiles](spec/SPEC.md#typed-cpu-programs) for the implemented language and [compatibility policy](../docs/spec/CPU.md) for target support.

## Find how to call a procedure

Run the query against the file where you’re writing the call. Omit the name to list visible procedures, including imported names and private local helpers.

```sh
./dev signature core/tests/integration/source_forms/logical_calls.vive pair
```

For `pair`, the report suggests `low, high = pair(x)` and `invoke pair(low, x, high) else refused`. The first form binds results in their declared order. The second passes every frame place in storage order and lets the caller handle refusal at a label. Replace the example names with your own places and label. The JSON includes input modes, the values available on each exit and the declaration location. For a generic frame procedure, quote a specialization such as `'take_payload<word>'` to inspect its concrete types.

For a package's public logical Surface calls, query the source directory or a
root `.vpkg` directly. For example:

```sh
./vive package signature surface/tests/inference/package-numeric-schemes/library --entry extrema.maximum
```

The report includes generic binders, modes, import/call hints and nonempty checked
effect requirements. Required definition bodies stay in the artifact for the
compiler. Physical Core-only package entries use the separate Source query.

The query reads headers before lowering indented procedure bodies, so you can use it while writing the caller. Scalar modules use the checked types, including inferred signatures. After building, invoke `./surface/vive signature FILE --entry NAME` directly or send a `signature` request to `./surface/vive serve` with `path`, optional `entry` and source overrides in `files`.

## Choose a guide

| Task | Guide |
| --- | --- |
| Find current work, qualified evidence and the next step | [Resume checkpoint](STATE.md), [machine checkpoint](PROGRESS.json), [plan](PLAN.md) |
| Look up language rules | [Surface specification](spec/SPEC.md), [HTML edition](spec/SPEC.html), [paired-spec maintenance](../docs/spec/README.md) |
| Lower, export or call native code | [Build and export](BUILDING.md), [Core interface](CORE_INTERFACE.md), [shared scalar calls](CALL_SHARING.md) |
| Choose a library | [Value modules](std/README.md), [typed libraries](../core/std/README.md) |
| Make a checked source edit or debug native code | [Checked editing](EDITING.md), [language server](../editors/vive/README.md), [debugging](../core/design/debugging.md) |
| Run independent behavior and native integration checks | [Testing](TESTING.md) |
| Review feature and resource coverage | [Features](FEATURES.md), [resource protocols](RESOURCES.md), [syntax lessons](SYNTAX.md) |
| Understand design choices and measurements | [Decisions](DECISIONS.md), [research map](RESEARCH.md), [token efficiency](TOKENS.md) |

The token target is at least 2x efficiency against equivalent direct Core authoring while preserving guarantees and execution efficiency. The development studies have not met that gate. The latest equal-factoring writer screen is near parity after accounting for Core comments. See the [token guide](TOKENS.md) for evidence and fair comparison rules.

Follow the repository and Surface `AGENTS.md` instructions and the [coordination protocol](../docs/agent-coordination.md) for interface changes.
