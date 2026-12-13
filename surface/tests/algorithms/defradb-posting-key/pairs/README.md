# Comparing borrowed posting keys

Two keys can carry the same label and different document IDs.
The [Surface comparison](../posting_pair.vive) reads both keys with
the [same decoder](../source.vive) and compares their encoded labels
with [std.bytes.equal](../../../../../core/std/bytes.vive). It returns
`InvalidLeft`, `InvalidRight`, `Different` or `Equal(left_id, right_id)`.
The left refusal takes precedence.

These two keys store the label `shared`.

<!-- vive:run -->
```sh
./vive run surface/tests/algorithms/defradb-posting-key/posting_pair.vive compare hex:642f892f892f892f0673686172656400012f89 hex:642f892f892f892f0673686172656400012f8a
```

```json
{"status":"ok","result":{"tag":"Equal","payload":[1,2]}}
```

The [Core caller](compare.vive) reads the [scalar fields](../words.vive)
of each decoded key. If the label spans have the same length, it compares
their bytes at every offset from 9 up to the terminator. It uses the
following three-word protocol.

| Kind | Left ID | Right ID | Meaning |
|---|---:|---:|---|
| 1 | left document's numeric ID | right document's numeric ID | Equal complete encoded label spans |
| 2 | 0 | 0 | Both keys decoded, different labels |
| 3 | 0 | 0 | Unsupported left key (takes precedence if both are unsupported) |
| 4 | 0 | 0 | Supported left key, unsupported right key |

## Replay

Run the [single-key and pair tests](../README.md#replay) together.
The runner translates the Core kind to the Surface tag while preserving
the order and value of both IDs. One control compares only the label
lengths. A second returns the left ID twice. Each must produce its
specific incorrect result on a case that distinguishes it.

Seven cases use actual Go v1.2.0 keys: two from the [distinct-label history](../../../../../docs/vive/results/defradb-current-postings-20261211.json) and five from the [duplicate-label history](../../../../../docs/vive/results/defradb-duplicate-label-20261211.json). The independent API IDs select each physical row before and after the update. On the first closed store, reversing the two `shared` keys must reverse IDs `(1,2)` to `(2,1)`. On the second, the original no longer matches the sibling, but the sibling still matches its own earlier key. The 16 synthetic cases cover ID-width and byte boundaries not present in those stores, including IDs 256 and `2^64-1`, empty labels, a final high-octet mismatch, moved NUL escapes and truncated inputs on either side.

## Earlier observations

The [earlier clients and harness](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/defradb-posting-key) used inline and shared lowering.
On wheel `5381906282` and Clang 18.1.8, inline and shared emission admitted both clients. For **each** caller the 23 cases yielded 46 Core Reference and 92 O0/O3 native observations. Each native call received separately allocated guarded buffers; both buffers and their canaries remained unchanged. Two admitted direct-Core mutants produced their predicted wrong answers: one accepted an equal-length pair differing in its last byte, the other repeated the left ID on equality. These controls add 4 Reference and 8 native observations.

Both comparisons use the same key decoder. The histories measure behavior on saved and synthetic inputs.
