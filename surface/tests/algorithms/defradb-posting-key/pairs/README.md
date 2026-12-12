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

The [standalone Surface caller](../posting_pair.vive) imports the same decoder and exposes `InvalidLeft`, `InvalidRight`, `Different`, and `Equal(left_id,right_id)`. It checks the left key first and does not read the right one if the left is already invalid. Labels and IDs are not copied into a collection. Both inputs remain separate read-only borrows. The checker maps only the outcome tags between the two representations; it uses the same independent ID, byte and canary expectations. No new pair-iteration syntax is needed for this operation.

## Replay

From the repository root on Linux, with a wheel compiler matching `core/runtime`:

```sh
python3 -B surface/tests/algorithms/defradb-posting-key/pairs/check.py \
  --wheel-compiler "$compiler" --cc clang
```

The [checker](check.py) uses the `after` and `other` keys from the [recorded second stop](../../../../../docs/vive/results/defradb-current-postings-20261211.json) for two cases. All remaining operands, including the same-label/different-document pair, are **synthetic wire controls**. They exercise both orders of IDs 256 and `2^64-1`, empty labels, length differences in either direction, a final high-octet mismatch, an escaped NUL changing position, and invalid or truncated operands on either side.

On wheel `5381906282` and Clang 18.1.8, both inline and shared emission admitted the two clients. For **each** caller the 18 cases yielded 36 Core Reference and 72 O0/O3 native observations. Each native call received separately allocated guarded buffers; both buffers and their canaries remained unchanged. Two admitted direct-Core mutants produced their predicted wrong answers: one accepted an equal-length pair differing in its last byte, the other repeated the left ID on equality. These controls add 4 Reference and 8 native observations.

The two treatments compare the consumer layer, not independent implementations of the decoder. Neither executes a database query or establishes benchmark or language-wide parity.
