# DefraDB block hashing

Measure the SHA-256 step of content identifier (CID) construction. Each call initializes a 104-byte context, hashes the same 334-byte DAG-CBOR parent block and finalizes a 32-byte digest. The suite reports time per **hashed byte**, including initialization and finalization. The block is already encoded when timing starts. [Canonical block](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/block_sha256/parent.cbor) · [Rust CID assertion](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/block_sha256/digest.rs)

From the repository root, select both profiles with the [suite](../../../../README.md).

```sh
./benchmarks/bench inputs defradb
./benchmarks/bench check 'defradb-sha256-parent*'
./benchmarks/bench run 'defradb-sha256-parent*'
```

`defradb-sha256-parent` compares checked Vive rounds with independently written C++ and Rust rounds. The `-native` profile selects Vive's instruction implementation and links the accelerated control into the C++ and Rust arms. Both profiles expose the same digest, byte count and final schedule words. [Profile definitions](case.toml) · [Portable hash](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/sha256/sha256.vive) · [Vive instructions](../../../../../core/std/native/sha256.vive) · [Control](native.c)

Before timing, the [driver](workload.cpp) compares the full digest with the one embedded in the expected CID and reconstructs the final context independently. It checks the empty input, padding boundaries, suffix bytes and invalid spans. A 31-byte digest destination exercises a late refusal after the input has updated the context.
