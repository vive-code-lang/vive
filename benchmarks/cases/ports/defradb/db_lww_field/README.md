# Canonical LWW genesis field blocks

`defradb-lww-genesis-fields` measures serialization of two last-writer-wins (LWW) blocks for a new Users document. One timed iteration writes `name = "John"` and `age = 27` in succession into the same reusable buffer. Both use priority 1 and the same collection version. The suite reports time per **field block**, dividing the pair's time by two. Scalar values are already encoded. Parent linking, hashing, document ID derivation and storage happen elsewhere in the genesis operation. [Case definition](case.toml) · [Wire format](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/genesis_block/LWW.md)

From the repository root, use the [suite](../../../../README.md) to check the wire bytes or measure the pair.

```sh
./benchmarks/bench inputs defradb
./benchmarks/bench check defradb-lww-genesis-fields
./benchmarks/bench run defradb-lww-genesis-fields
```

The [driver](workload.cpp) checks the length and every emitted byte against the Rust host's stored blocks. It checks that a short or aliased output preserves the buffer, and that invalid UTF-8 in a field name or collection version leaves exactly the prefix written before that string. Each refusal preserves the caller's length slot. [Stored block bytes](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/bootstrap_typed_client/natural-history.json) · [Creation fixture](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/genesis_block/test_create.py)
