# Search as a reusable Source library

The [Surface search module](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/search.vive) calls a
[Core search provider](../../../../core/std/search.vive) over a borrowed
span of unsigned words. The caller supplies a span sorted in ascending order.
Each returned index is relative to that span, including when the caller
passes a window of a larger buffer.

For the span `[2, 5, 5, 9]`, compare a repeated key with a missing key.

| Query | Key 5 | Key 7 |
| --- | --- | --- |
| `lower` (first index with a value ≥ the key) | `1` | `3` |
| `upper` (first index with a value > the key) | `3` | `3` |
| `bounds` | `Found(1, 3)` | `Missing(3, 3)` |
| `find` | `Ok(1)` | `Err(3)` |

For an empty span, both insertion indices are zero. Invalid window geometry
fails before the client publishes a result. See the [provider-backed
cases](../search-provider/CASES.json) for complete expected outputs.

## Check the current module

After [building the compiler](../../../README.md), run these commands from
the repository root. The bundled `std.search` selects its Core provider.
See the [module guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/README.md#choose-a-module-and-provider)
if the project supplies its own `std/search.vive`.

<!-- vive:run -->
```sh
scratch=$(mktemp -d)
client=surface/tests/stdlib/search-provider/application.vive
./surface/vive check "$client"
./surface/vive emit-core-export "$client" --entry run --output "$scratch/run.vive"
core/.lake/build/bin/vive check "$scratch/run.vive"
```

The first check prints `"status":"checked"` for the Surface module. The final
check reports the number of procedures Core admitted. The [provider
qualification](../search-provider/QUALIFIED.md) records runtime observations
for the same client. Its 46 rows reuse sixteen original search histories and
eight window geometries, with projections for the different queries.

## Inspect the original Surface implementation

The [original search module](https://github.com/vive-code-lang/vive/blob/0f07c72dac055929e7ad658aaa87f88d694b80ee/surface/std/search.vive)
implemented binary search in Surface. The [three-module client](client.vive)
shared that implementation with its [policy module](policy.vive).
The [contract](CONTRACT.md) was frozen at `0db93fa4d`. Sixteen known answers
covered bounds, lower and upper. Eight [additional histories](CASES.json)
exercised windows, including invalid geometry. The original [runner](check.py)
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
