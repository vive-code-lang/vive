# Blockstore hash-on-read

Use this integration when the Rust blockstore should delegate SHA2-256 digest comparison to checked Vive. The build command below enables verified reads; inbound verification is a separate option. `--block-verify-core CORE` installs the checked SHA2-256 verification path in the Rust blockstore. `DefraBlockstore::get` first retrieves the stored bytes. When hash-on-read is enabled and a block was found, `verify_hash` lends both the data and the CID's claimed digest to Vive. The checked procedure hashes the entire data and compares the complete 32-byte digest. A truncated SHA2-256 claim, including an exact prefix, is a mismatch. [Procedure](verify.vive) · [Rust binding and regression](upstream.patch)

The native entry returns a decision word on success. Zero reports a mismatch and Rust returns `Error::HashMismatch` containing the requested CID. One accepts the SHA2-256 digest. Two skips an unsupported multihash code before touching the workspace, and Rust logs its original warning with the code and CID. The host supplies a 136-byte workspace and keeps the storage result, logging and error construction. This option selects verified reads. Add `--verify-inbound` to apply the checked comparison to received blocks as well.

The maintained `hash_verification::sha256_digest_must_match_in_full` test stores a block under a 31-byte matching SHA2-256 prefix and checks the actual `get` error after enabling verification.


Build the patched checkout from the repository root after building `nativeC`:

```sh
(cd core && lake build nativeC)
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-verify --block-verify-core "$PWD/core"
(cd /path/to/new/defradb-verify && cargo test --locked --profile super-dev --manifest-path crates/blockstore/Cargo.toml sha256_digest_must_match_in_full)
```

## Incoming blocks

`--block-verify-core CORE --verify-inbound` uses the same native comparison in `verify_block_cid` for CAR, push-log, Bitswap and signature-block callers. A mismatch yields `CidVerificationFailed`, and an unsupported multihash yields `UnsupportedHashAlgorithm` with the code and CID. The original CAR receiver calls this function for every record before it begins storage. A failed verification rejects the entire response. [Strict binding and prefix test](inbound.patch)
