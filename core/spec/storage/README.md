# Storage boundary regression cases

Run this replay when changing [typed storage](../SPEC.md#vc-007), [loans](../SPEC.md#vc-005) or the [C export boundary](../SPEC.md#vc-013). It checks what the caller can observe in the result slot and in borrowed bytes on success, refusal and fault.

## Run the replay

Start at the repository root with Python 3, the [Core Lean toolchain](../../README.md#try-it) and a C11 compiler on `PATH`. The [runner](replay.py) uses `CC` or `cc` and compiles the emitted C at `-O2` in a temporary directory.

```sh
(cd core && lake build vive nativeC)
python3 core/spec/storage/replay.py
```

A passing replay exits with status 0. Expect a diagnostic about a live read span on `n` partway through the output. The runner checks that the invalid division fails at the `divmod` line and continues to the Reference and C checks. The last line reports the scalar, map, layout, reborrow and host admission cases. The [paired conformance runner](../../../docs/spec/README.md#normal-commands) also invokes this replay.

## Which case exercises the boundary?

| Fixture | Expected observation |
| --- | --- |
| [Table arithmetic](../examples/storage-table-arithmetic.vive) | Formula fallback, literal lookup and division, including preservation on a zero divisor, yield the scalar `44`. |
| [Borrowed division](../examples/storage-borrowed-division.vive) | `ref.local observer n` creates a live read loan. `divmod q n n divisor` would overwrite `n` with the remainder, so the checker rejects the procedure. |
| [Byte maps](../examples/storage-byte-map.vive) | Fifteen cases cover preflight, element conversion, byte order, refusal, fault and 24-bit in-place updates. The mapper mutates its local context, and each element starts with the original captured word. |
| [Read-only reborrows](../examples/storage-byte-map.vive) | `share` lends its mutable view twice to `read_pair`. Once the reader returns, `share` can write through the parent. Two cases cover a sum that fits and a sum that exceeds one byte. |
| [Layout family](../examples/storage-layout-family.vive) | All four pairings of input and output field order have independent expected bytes. |
| [C host admission](native.c) | The host exercises overlapping readers, a partially overlapping writer, a null nonempty view and a result alias. |

## Trace a partial write

The `convert` map reads big-endian 16-bit elements and writes the incremented values as bytes. Start the output at `[9, 9, 9]`. Input bytes `[0, 1, 0, 4]` produce `[2, 5, 9]` and a count of `2`. If the second element is `13`, the mapper refuses after publishing the first byte. If it is `14`, the mapper faults at the same point. Both leave `[2, 9, 9]`. A short destination fails preflight before any element is written.

The [Reference assertions](Reference.lean) inspect both the fault marker and the final views. The [C caller](native.c) observes a false return for both unsuccessful conversions, the completed prefix, and its original count sentinel `999`. When changing a storage rule, update the independent expected outcomes for each affected observer alongside the [rule and fixture](../SPEC.md#vc-007).
