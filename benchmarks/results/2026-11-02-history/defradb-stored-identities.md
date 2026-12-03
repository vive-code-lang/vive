# Stored DefraDB identities

Both native kernels process the same 59 identities from the stored-block journal at DefraDB Rust revision `76e33a06`. The CID kernel formats 36 binary bytes into multibase text. The UUIDv5 kernel hashes the production 16-byte namespace and each 59-byte CID string, then sets the UUID version and variant bits. Every arm verifies all 59 original outputs. The SHA-1 preflight also checks the complete 92-byte mutable context and 20-byte digest against an independently generated oracle. [Fixtures and original receivers](../../studies/defradb/identity_index/) · [Native registry](../../coverage/defradb-identity-native.json)

One timed call scans 59 prepared records. The clock includes the original per-row output checks. File reads and the full-state preflight happen before the clock. Each host runs twelve balanced paired blocks under each of two independent seeds, comparing Core `b5df8260c` and `c6014b6e7` with Clang++ and Rust. The table gives the post-unification median in nanoseconds per stored identifier and the paired median ratios in seed order. [Raw checks and both seeds](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/stored-identities-native.json.gz)

| Host | Operation | Post ns per ID | Post / pre | Post / Clang++ | Post / Rust |
| --- | --- | ---: | ---: | ---: | ---: |
| Xeon Platinum 8573C | CID text | 83.0 / 83.0 | 1.00 / 1.00 | 3.60 / 3.60 | 2.73 / 2.73 |
| Apple M5 Max | CID text | 42.5 / 61.3 | 0.99 / 0.98 | 3.33 / 4.02 | 3.03 / 3.32 |
| Xeon Platinum 8573C | UUIDv5 seed | 95.3 / 95.2 | 1.00 / 0.99 | 0.34 / 0.34 | 0.30 / 0.30 |
| Apple M5 Max | UUIDv5 seed | 204.7 / 239.5 | 1.00 / 1.01 | 0.70 / 0.77 | 1.05 / 1.18 |

CID formatting is the only operation that passes the repeat screen. Both hosts pass against both Clang++ and Rust. Neither operation passes against the previous Core compiler. M5's second UUIDv5 comparison to Rust includes parity in its paired 95% interval. The native checks use Clang 18.1.3 and Rust 1.88.0 on Xeon and Apple Clang 21.0.0 and Rust 1.96.0 on M5.

Each CID produces 58 base32 digits. Vive extracts each digit from a pair of input bytes and uses arithmetic to choose a letter or number. Both independent native references read seven complete five-byte groups, emit eight digits from each group, and encode the final byte separately. On the same 177 verified calls, the two Vive builds execute 1,714 guest instructions per CID, the original Clang++ control executes 439, and Rust executes 615. Grouping reduces a matched Clang++ arithmetic-alphabet loop from 1,335 to 560 instructions per CID. With a table alphabet, it reduces the count from 1,164 to 447. The checked Vive path still executes 379 more instructions per CID than the matched per-digit arithmetic C++ loop. [Checked formatter](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/defradb/cid_text/text.vive) · [CID grouping investigation #187](https://github.com/vive-code-lang/vive/issues/187) · [Matched controls](../../studies/defradb/identity_native/) · [Measured instructions and hardware calls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/stored-identities-controls.json.gz)

The SHA-1 provider affects the UUIDv5 result. The checked Vive x86-64 speed build dispatches eligible blocks to its SHA-1 instruction backend. The live Xeon observer counted exactly 354 hardware blocks in each Vive arm, covering 59 seeds, two blocks per seed and the driver’s preflight, warmup and measured scans. Its M5 build uses the scalar fallback. The independent Clang++ baseline expands an 80-word schedule, and Rust uses a rolling 16-word schedule. Both implement portable SHA-1 and return the same context and digest. The original production Rust DocID constructor and hardware-selected Rust/OpenSSL comparisons run in their own registered studies. [Checked SHA-1 backend](https://github.com/vive-code-lang/vive/blob/367d16c89b80271f0aff138df37a88346da8e43a/core/runtime/vive_sha1_block.h) · [Original provider and constructor studies](../../studies/defradb/identity_index/)

```sh
./benchmarks/bench prepare db-cid-text-stored-journal db-docid-v5-stored-journal \
  --before /path/to/b5df8260c --after /path/to/c6014b6e7 --out /tmp/identity-inputs
./benchmarks/bench check --prepared /tmp/identity-inputs --out /tmp/identity-checked
./benchmarks/bench run --built /tmp/identity-checked --blocks 12 --sample-ms 1 --seed 20261102 --out /tmp/identity-a
./benchmarks/bench run --built /tmp/identity-checked --blocks 12 --sample-ms 1 --seed 7112026 --out /tmp/identity-b
./benchmarks/bench study defradb-stored-identity-controls --built /tmp/identity-checked --out /tmp/identity-controls
```
