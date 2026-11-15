# DefraDB block hashing

From the repository root, run `./benchmarks/bench check defradb-sha256-parent` to check this workload or `./benchmarks/bench run defradb-sha256-parent` to time it. Maintained shapes: `defradb-sha256-parent`.

Each call initializes the 104-byte SHA-256 context, hashes the complete 334-byte DAG-CBOR parent block, finalizes it and returns the full 32-byte digest. The expected digest comes from the CID in the pinned Rust integration test. An independent message-schedule oracle verifies the remaining public context bytes. Padding boundaries, short views, alias refusals and preserved suffixes are checked before timing. [Canonical parent](../../../../../ports/defradb/block_sha256/parent.cbor) · [Pinned CID assertion](../../../../../ports/defradb/block_sha256/digest.rs)

The portable profile runs checked Vive and independently written C++ and Rust
rounds. The native profile compares Vive-authored instructions against the C++
and Rust controls' accelerated implementation. All arms publish the chaining
state, byte count and final message schedule. [Checked hash](../../../../../ports/defradb/sha256/sha256.vive) · [Vive instructions](../../../../../ports/defradb/sha256/instructions.vive) · [Control implementation](native.c)
