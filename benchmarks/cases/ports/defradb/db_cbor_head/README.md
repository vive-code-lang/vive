# DAG-CBOR item heads

This directory supplies shared DAG-CBOR fixtures and controls to the native DefraDB cases. It is not a standalone timed case. Use `./benchmarks/bench list --area defradb` to select a maintained consumer.

Each iteration writes the 31 item heads in the canonical 334-byte composite parent block. Setup walks the encoded block to recover major types, arguments and original bytes. The checks also cover the registered 255-byte LWW payload, larger integer widths, short buffers and overlapping outputs. Timing includes each checked head write. Rust's block writer still owns the sink and payload copying. [Parent block](../../../../../ports/defradb/block_sha256/parent.cbor) · [Upstream block writer](../../../../../ports/defradb/dag_cbor_head/upstream.patch) · [LWW fixture](../../../../../ports/defradb/dag_cbor_head/block.rs)
