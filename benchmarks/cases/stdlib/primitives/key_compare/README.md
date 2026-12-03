# DefraDB public DocID comparison

When two live documents compete for a unique index entry during replication, DefraDB assigns the entry to the smaller public document ID. This case measures the byte comparison after the holder’s ID has been resolved. Each timed native call borrows two 40-byte strings, checks the input and output ranges, and writes `0`, `1` or `2` for less, equal or greater. The reported unit is one comparison. ID lookup and index writes happen outside this workload. [Upstream decision](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/manager/unique.rs#L84-L116) · [Port binding](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/unique_index/binding.rs)

## Choose a prefix length

The harness builds 128 separately stored pairs from eleven `bae-<uuid>` strings recorded by the pinned Rust CLI. It shuffles the pairs with the sample seed before timing. Each shape fixes how far the comparison must scan. [Recorded IDs](../../../../../docs/vive/research/defradb-2026-10-25/independent-controls/cursor-results.json) · [Public format](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/doc_id.rs#L97-L106)

| Case | Pair construction | First differing byte (zero-based) |
| --- | --- | --- |
| `defradb-docid-early` | Two distinct recorded IDs | 4, 5 or 6 |
| `defradb-docid-equal` | Two copies of one ID | All 40 bytes match |
| `defradb-docid-late` | Two copies with final digits `0` and `f`, alternating which side is smaller | 39 |

The Core comparator reads the first eight bytes as a big-endian word. For a 40-byte ID it can return immediately on an early mismatch. Both the equal and late shapes reach the final word. C++ uses `memcmp` and Rust uses slice ordering. Compare shapes to see whether a change affects the first word or the cost of scanning the rest. The pair distribution is controlled by the fixture. [Core procedure](../../../../../core/std/byte_order.vive) · [C++ control](baseline.cpp) · [Rust control](baseline.rs)

## Check and time

From the repository root, use the quoted pattern to include the equal case alongside the default early and late cases. [Suite setup](../../../../README.md) · [Case definitions](case.toml)

```sh
./benchmarks/bench check 'defradb-docid-*'
./benchmarks/bench run 'defradb-docid-*'
```

Before timing, the harness checks each pair against a byte-by-byte comparison and verifies that both inputs still match their originals. It also checks proper prefixes, unsigned bytes, overlapping readers and empty views. Refused calls cover null pointers, wrapping address ranges and overlap with the result word. [Harness](workload.cpp) · [Byte-order checks](../../../../../core/bench/byte-order/README.md)

Field ordering also compares strings in the port. For earlier implementations, see the original integration and library extraction. [Field ordering](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/order_by/field_order.rs) · [Original integration](https://github.com/vive-code-lang/vive/commit/3330324b6) · [Library extraction](https://github.com/vive-code-lang/vive/commit/e72de58ae)
