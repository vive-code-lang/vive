# Search belongs in the source

This provider-free policy finds the complete range matching a key in a sorted
read-only Words span. `Found(lower,upper)` names the half-open match range;
`Missing(lower,upper)` has equal insertion indices. An empty input is a successful
Missing result. Both indices are relative to the supplied span.

The [Source program](source.vive) implements binary search with an overflow-safe
midpoint, explicit key/position domains and checked direct element/count reads.
Ordinary helpers, while loops and a named outcome suffice. No provider wrapper,
compiler change, new grammar or ABI is involved.

Sortedness is a caller/workload precondition. The program neither scans the input
to validate it nor makes Words a statically sorted collection. Do not apply the
sorted-input answer table to arbitrary unsorted input.

The [contract](CONTRACT.md), [16 literal histories](CASES.json) and
[handwritten Core adapter](controls.vive) were frozen at `4407ed186` before the
Source program was written. The Core adapter uses the existing optimized
`core/std/search.vive`; it is not an inflated assembly control.

At `65f74ddd8` plus captured new test files, the Core control first passes
16 Reference / 32 native observations. The Source policy then passes
32 Reference / 64 native observations across inline/shared requests and GCC
O0/O3. These are comparisons over the same 16 answers, not 48 independent cases.
Full outcome tags, both indices and unchanged backing match. Cases include
duplicates, empty roots, high-bit/maximal words and nonzero host origins.
Normal Source check, selected API and dependency context also pass, with only
`bounds` and its private `bound` helper in the selected closure.

Both runs finish on their first attempt with actual exit0 and inspected passing
reports. All six owned executables are retired; existing Core tools/cache stay
available. No Rust build or unrelated broad qualification is needed.

```sh
python3 surface/tests/algorithms/word-search/runtime.py core /tmp/vive-search-core
python3 surface/tests/algorithms/word-search/runtime.py source /tmp/vive-search-source \
  --core-report /tmp/vive-search-core/report.json
```

The receiver captures exact inputs, compiler sources and prebuilt tool identities
and refuses changes during execution. This finite composition establishes no
sortedness proof, native theorem, timing/binary-size win or whole-agent token gate.

The [Darwin arm64 qualification](DARWIN.md) runs these same 16 inputs on the
M5 Max with the local Reference machine and Apple Clang O0/O3.
