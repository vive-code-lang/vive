# Sharing procedure calls

When Surface emits a callable Core procedure, it can expand a helper at each call site or emit the helper once and leave calls to it. Choose a strategy with `--calls` on [callable exports](BUILDING.md#export-runtime-inputs) and library builds. This choice affects the generated Core. The native compiler makes its own inlining decisions.

| Strategy | How Surface emits the entry |
| --- | --- |
| `inline` (default) | Expand eligible helper bodies when the reachable graph is acyclic and the expansion fits. Otherwise use shared procedures. |
| `shared` | Keep reachable helpers as separate procedures. Use this to inspect the call boundaries. |
| `auto` | Start with the same decision as `inline`. For a large acyclic graph, also expand eligible leaves used at one site in both the source and lowered graphs. |

## Inspect the decision

In the [call planning example](tests/build/call-planning/source.vive), `deep6` calls `d6`. Each level calls the next twice, down to `leaf(x) = x + 1`. Fully expanding `deep6` would copy `leaf` 64 times. After the [toolchain setup](README.md#start-here), export it from the repository root and inspect the source map.

<!-- vive:run -->
```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/call-planning/source.vive \
  --entry deep6 --calls auto --output "$scratch/deep6.vive" --map "$scratch/map.json"
python3 - "$scratch/map.json" <<'PY'
import json, sys
with open(sys.argv[1]) as source_map:
    plan = json.load(source_map)["call_selection"]
print(plan["selected"], plan["reason"], plan["expansions_capped"])
PY
cd core
.lake/build/bin/nativeC reference "$scratch/deep6.vive" surface_export 1
```

```text
shared inline-limit 128
{"status":"ok","result":128}
```

The first 128 counts the entry and every occurrence of a reachable helper. This count fits the limit, but the projected frame or body exceeds its budget. The last command passes 1 to the exported entry and returns 128 because the calculation adds 64 copies of 2. At input 1023, the sum reaches 65,536 and exceeds the result domain. Reference returns `{"status":"err","result":null}`.

`call_selection` appears for every `auto` request and whenever the default `inline` selects sharing. The [planner](../core/Vive/Surface/CallPlan.lean) counts each call site in a loop once, independent of the runtime trip count. The [emitter](../core/Vive/Surface/Export.lean) checks the source and lowered graphs before expanding any bodies.

| Reason | Interpretation | Example |
| --- | --- | --- |
| `within-budget` | The reachable graph fits all estimates. | `repeat` expands four procedure occurrences. |
| `recursive` | A reachable cycle needs shared procedures. | See the [mutual recursion test](tests/component/test_call_planning.py). |
| `expansion-limit` | At least one graph exceeds 128 occurrences. The reported source count saturates at 129. | `deep8` reports 129. |
| `inline-limit` | Some projected procedure exceeds 256 frame slots or 8,192 body lines. | `deep6` reports 128. |

## Admission and failure

Both strategies preserve the callable contract. Surface evaluates scalar arguments from left to right. A helper that writes a value parameter changes its own copy. Core checks the places available on each continuation. For the scalar word export, a refused helper propagates to the entry's trap path. The C entry returns `false` and leaves the caller's result word intact. The [interface guide](CORE_INTERFACE.md#direct-runtime-scalar-export) describes that ABI.

Sharing allows mutually recursive helpers to retain calls to one another. Inference must establish consistent parameter and return contracts throughout the cycle. Reference execution uses fuel, and a native recursive call needs stack space. See the [composition rule](spec/SPEC.md#s-module-023).

## Measured result

The [October 2026 study](https://github.com/vive-code-lang/vive/blob/c7d3bd5b6810c1fda2bd4b8c8d1ed65e7ac68653/surface/CALL_SHARING.md) compared explicit inline and shared emission for a four-step arithmetic helper. Sharing reduced emitted Core and C from two calls onward. For each compiler, all stripped test executables had the same size across the four call counts, both strategies and optimization levels. The drivers used the platform C library and loader.

| Repeated calls | Inline | Shared |
| --- | --- | --- |
| 1 | Core 1,434 B<br>C 3,013 B | Core 1,548 B<br>C 3,252 B |
| 2 | Core 2,534 B<br>C 5,338 B | Core 1,881 B<br>C 3,905 B |
| 4 | Core 4,734 B<br>C 10,029 B | Core 2,575 B<br>C 5,231 B |
| 8 | Core 9,134 B<br>C 19,412 B | Core 3,965 B<br>C 8,071 B |

At eight calls, sharing reduced object text under `-Os` by 11 B with Clang 18 and 8 B with GCC 14. Under `-O2`, both Clang objects had 36 B of text and the GCC text grew by 23 B. The stripped executables occupied 14,376 B with Clang and 14,360 B with GCC. The [raw report](../docs/spec/results/surface-call-sharing.json) records flags, sizes and 47 input cases across the four call counts, checked against an arithmetic-series formula through Reference and native execution. The [shared export corpus](../docs/spec/results/surface-shared-exports.json) covers 393 cases across 26 entries, including repeated arguments, parameter assignment, short-circuit traps and Rust calls.

## Reproduce

For the maintained planner, the [component tests](tests/component/test_call_planning.py) check selection, source maps, grouping, recursion and error propagation. Run them from the repository root after building the tools.

```sh
python3 -m unittest surface.tests.component.test_call_planning
```

To replay the size study, use the [instructions at the measured revision](https://github.com/vive-code-lang/vive/blob/c7d3bd5b6810c1fda2bd4b8c8d1ed65e7ac68653/surface/CALL_SHARING.md#reproduce) in a checkout of that revision. Its 32-call capacity control expects default emission to refuse with `S_LIMIT` and checks seven inputs with explicit sharing. The current default exports that fixture with `selected: shared` and `reason: inline-limit`, so the original refusal assertion belongs to the historical replay.
