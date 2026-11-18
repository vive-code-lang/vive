# Vive Surface

Surface is Vive's higher-level source language and frontend, owned by Shahzad's team. It checks and lowers its supported development profiles through Core, the lower-level language and systems layer owned by Jeff's team. The root `./vive` numeric prototype remains separate. Broader S0 and production syntax are still candidates.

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

The example returns 210. The CLI runs the compiled Lean frontend from `core/.lake/build/bin/surfaceCompiler`. These examples bind the input during emission. `build` also uses a system C compiler. For runtime inputs, callable libraries, generated headers and provider integration, use the [build and export guide](BUILDING.md). Consult the [implemented profile](spec/SPEC.md#implemented-scalar-development-profile) before using other S0 examples.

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
| Make a checked source edit or retrieve context | [Checked editing](EDITING.md) |
| Run independent behavior and native integration checks | [Testing](TESTING.md) |
| Review feature and resource coverage | [Features](FEATURES.md), [resource protocols](RESOURCES.md), [syntax lessons](SYNTAX.md) |
| Understand design choices and measurements | [Decisions](DECISIONS.md), [research map](RESEARCH.md), [token efficiency](TOKENS.md) |

The token target is at least 2x efficiency against equivalent direct Core authoring while preserving guarantees and execution efficiency. The development studies have not met that gate. The latest equal-factoring writer screen is near parity after accounting for Core comments. See the [token guide](TOKENS.md) for evidence and fair comparison rules.

Follow the repository and Surface `AGENTS.md` instructions and the [coordination protocol](../docs/agent-coordination.md) for interface changes.
