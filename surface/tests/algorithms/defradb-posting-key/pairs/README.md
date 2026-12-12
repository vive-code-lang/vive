# Compare two borrowed posting keys

[`posting_pair`](compare.vive) is a hand-written Core caller of the [Surface posting decoder](../source.vive). The replay emits `inspect` as `surface_export` afresh and appends the caller to the emitted program without rewriting the decoder. The caller invokes that export once per key, including when the left key is unsupported. It does not parse the prefix, escapes or document ID itself.

On an ordinary Core return, the three scalar words are:

| Kind | Left ID | Right ID | Meaning |
|---|---:|---:|---|
| 1 | left document's numeric ID | right document's numeric ID | Equal complete encoded label spans |
| 2 | 0 | 0 | Both keys decoded, different labels |
| 3 | 0 | 0 | Unsupported left key (takes precedence if both are unsupported) |
| 4 | 0 | 0 | Supported left key, unsupported right key |

Both spans start at offset 9. Unequal ends imply unequal lengths; otherwise the caller compares every byte in `[9,end)` until the first mismatch. The span includes escaped NUL (`00 ff`), literal slash and high octets, but not the terminator, delimiter or integer suffix. Thus two equal labels need not identify the same document. IDs are node-local unsigned words in input order. A failed Core call or byte load is an error return, not one of the four outcomes.

The [Surface caller](../posting_pair.vive) imports the same decoder and exposes `InvalidLeft`, `InvalidRight`, `Different`, and `Equal(left_id,right_id)`. It stops on an invalid left key. Otherwise it passes two borrowed label windows to `std.bytes.equal`, backed by the checked `byte_order.vive` provider. It neither copies labels into a collection nor treats IDs as part of label equality. The checker translates only the outcome tags; ordered IDs and input bytes have the same independent expectations. No new pair-iteration syntax is needed for this operation.

## Replay

From the repository root on Linux, with a wheel compiler matching `core/runtime`:

```sh
python3 -B surface/tests/algorithms/defradb-posting-key/pairs/check.py \
  --wheel-compiler "$compiler" --cc clang
```

Seven cases use actual Go v1.2.0 keys: two from the [distinct-label history](../../../../../docs/vive/results/defradb-current-postings-20261211.json) and five from the [duplicate-label history](../../../../../docs/vive/results/defradb-duplicate-label-20261211.json). The independent API IDs select each physical row before and after the update. On the first closed store, reversing the two `shared` keys must reverse IDs `(1,2)` to `(2,1)`. On the second, the original no longer matches the sibling, but the sibling still matches its own earlier key. The 16 synthetic cases cover ID-width and byte boundaries not present in those stores, including IDs 256 and `2^64-1`, empty labels, a final high-octet mismatch, moved NUL escapes and truncated inputs on either side.

On wheel `5381906282` and Clang 18.1.8, inline and shared emission admitted both clients. For **each** caller the 23 cases yielded 46 Core Reference and 92 O0/O3 native observations. Each native call received separately allocated guarded buffers; both buffers and their canaries remained unchanged. Two admitted direct-Core mutants produced their predicted wrong answers: one accepted an equal-length pair differing in its last byte, the other repeated the left ID on equality. These controls add 4 Reference and 8 native observations.

The two treatments compare the consumer layer, not independent implementations of the decoder. Neither executes a database query or establishes benchmark or language-wide parity.
