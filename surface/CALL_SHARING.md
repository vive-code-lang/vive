# Sharing procedure calls

A callable export keeps each reachable helper in the checked call graph. Repeated calls can share one definition. The native compiler may inline those calls.

## Inspect a call boundary

From the repository root, export [a function that doubles the result of its helper](tests/build/call-planning/source.vive) and run the exported procedure.

<!-- vive:run -->
```sh
d=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/call-planning/source.vive \
  --entry deep8 --output "$d/export.vive" --map "$d/map.json"
./vive run "$d/export.vive" --entry deep8 --inputs 0
```

The result is 256. The source map traces generated instructions to the selected declarations. For several entries in one module, use [grouped exports](BUILDING.md#export-runtime-inputs). A bundled export imports the defining file, so keep that file available.

## Admission and failure

The checked frame describes each operand and both exits. The [call controls](tests/component/test_call_planning.py) exercise repeated calls, ordered arguments, an overflow before multiplication by zero and mutual recursion. They replay the [independent expected results](tests/build/call-planning/CASES.json) through both individual and bundled exports.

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

Run the current call controls from the repository root.

```sh
python3 -m unittest surface.tests.component.test_call_planning
```

To replay the size study, use the [instructions at the measured revision](https://github.com/vive-code-lang/vive/blob/c7d3bd5b6810c1fda2bd4b8c8d1ed65e7ac68653/surface/CALL_SHARING.md#reproduce) in a checkout of that revision.
