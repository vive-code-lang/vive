# Blockstore hash-on-read

`--block-verify-core core` installs a checked digest comparison in the pinned Rust blockstore. `DefraBlockstore::get` calls it when hash-on-read is enabled and the lookup finds a block. The caller still enables hash-on-read at runtime. Add `--verify-inbound` to use the same comparison when accepting a block from a peer. [Rust port setup](../integration.md#build-the-port)

## Exercise both checks

From the Vive repository root, set `upstream` to a local `defradb.rs` checkout containing the [pinned revision](../port.py). The materializer clones it into a new directory. Use the checkout’s Rust toolchain for the two Cargo tests.

```sh
(cd core && lake build surfaceCompiler nativeC)
out=$(mktemp -d)
python3 ports/defradb/port.py "$upstream" "$out/verify" \
  --block-verify-core "$PWD/core" --verify-inbound
(cd "$out/verify" && cargo test --locked --profile super-dev \
  --manifest-path crates/blockstore/Cargo.toml sha256_digest_must_match_in_full)
(cd "$out/verify" && cargo test --locked --profile super-dev \
  --manifest-path crates/blockstore/Cargo.toml truncated_sha256_is_not_an_inbound_block)
```

Both regressions present a CID containing the first 31 bytes of the correct SHA2-256 digest. The first stores the block and checks the error from `get`. The second passes the bytes directly to `verify_block_cid`. A passing test has rejected the short claim through its respective caller. [Read regression](upstream.patch) · [Inbound regression](inbound.patch)

## Incoming blocks

CAR, push-log, Bitswap and signature-block callers use `verify_block_cid`. The CAR receiver checks all records before storage, so one rejected record rejects the response. The read path uses a different policy for unsupported algorithms.

| Completed verdict | Stored block with hash-on-read enabled | Incoming block |
| --- | --- | --- |
| `0` · SHA2-256 mismatch or digest length other than 32 | `HashMismatch` | `CidVerificationFailed` |
| `1` · all 32 bytes match | Return the block | Accept the block |
| `2` · unsupported multihash code | Warn and return the block | `UnsupportedHashAlgorithm` |

Rust lends the block, claimed digest and a separate 136-byte workspace to [`block_verify`](verify.vive). For code `0x12`, Vive hashes the entire block and compares the digest. For other codes, it returns `2` before using the workspace. Rust maps a failed native call to an internal error and builds the CID-specific errors and warnings for completed calls.
