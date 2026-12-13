# Search a sorted word span

The [standard search module](../../../../core/std/search.vive) reads an
ascending span. `lower_bound` returns the first position with a value at
least the key. `upper_bound` returns the first with a larger value.
`binary_search` returns the first equal position on success and the
insertion position on refusal.

The [policy](policy.vive) reports a hit as `1, first, stop` and a miss as
`0, pos, pos`. The [client](client.vive) passes a word subspan directly.
Its positions start at zero within that subspan. The [example with a
variant](../../../../examples/stdlib/search.vive) returns a named report.

## Check the current module

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/search/client.vive --entry window --inputs span:8,1,3,3,5 1 5 3
```

```json
{"status":"ok","result":[1,1,3]}
```

```sh
python3 surface/tests/stdlib/search/check.py /tmp/vive-search
```

Choose a fresh output directory. The [runner](check.py) reuses the
16 arithmetic answers pinned in [CASES.json](CASES.json) for bounds
and both projections. Eight further cases cover window geometry.
Each runs through the original source and a relocated bundle in
Reference and native C at `-O0` and `-O3`. The runner checks full
backing arrays and untouched refusal slots and saves `report.json`.

## Inspect the original Surface implementation

The [original search module](https://github.com/vive-code-lang/vive/blob/0f07c72dac055929e7ad658aaa87f88d694b80ee/surface/std/search.vive)
implemented binary search in Surface. The [three-module client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/search/client.vive)
shared that implementation with its [policy module](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/search/policy.vive).
The [contract](CONTRACT.md) was frozen at `0db93fa4d`. Sixteen known answers
covered bounds, lower and upper. Eight [additional histories](CASES.json)
exercised windows, including invalid geometry. The original [runner](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/search/check.py)
stages the search module from the checkout without supplying a Core provider.
Its unflagged checks produce `S_LIBRARY` with the provider-backed implementation.

The run at `0db93fa4d` plus captured sources and prebuilt tools recorded
112 Reference and 224 native observations across both call modes and GCC
O0/O3. The captured inputs match implementation `0f07c72da`. The
[retention summary](../../../../docs/research/results/stdlib-word-search-linux.json)
identifies the release asset. The [original replay notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/stdlib/search/README.md)
give the counts by query and the observer controls.

To inspect the saved observations, use the [release restoration
workflow](../../../../docs/artifacts/README.md) from the repository root.

```sh
python3 scripts/artifacts.py restore stdlib-word-search-linux --from release
packet=.research-cache/evidence/pattern-in-scope/stdlib-word-search-linux-20261113
python3 -O "$packet/review_saved.py" "$packet"
```
