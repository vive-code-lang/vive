# DAG-CBOR item heads

The native DefraDB cases share a captured parent block and byte-view checks from this directory. Select the case that uses the fixture you need.

| Fixture | Where it is used |
| --- | --- |
| [Parent bytes](parent_block.hpp) | The [SHA-256 case](../db_block_sha256/README.md) hashes the entire [334-byte encoded block](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/block_sha256/parent.cbor). |
| [C++](byte_abi.hpp) and [Rust](byte_abi.rs) byte-view checks | The [SHA-256](../db_block_sha256/README.md), [field encoding](../db_lww_field/README.md) and [overlapping match](../db_regolith_match/README.md) controls validate spans and required disjointness at the call boundary. |

Run `./benchmarks/bench list --area defradb` from the repository root to see the maintained consumers and their units.

The [original item-head experiment](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/cases/ports/defradb/db_cbor_head) timed the 31 head writes in the parent block. Use that revision for its driver and [the block writer patch](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/dag_cbor_head/upstream.patch) for the Rust integration.
