# Check replication between two DefraDB builds

Run `defradb-rust76-http-replication` to test whether the stock and substituted Rust DefraDB servers exchange the same documents. The driver runs each server as both writer and replica, including the two same-build pairings. Each direction starts two fresh local databases and establishes a real peer connection. The writer creates three documents, queries a Unicode-insensitive filtered page, updates the first label to `É_new` and waits for the replica. The replica must return the original document IDs, labels, sequence values and both pages. The page selects sequence 3 before the update and sequence 2 afterward.

The driver builds Rust DefraDB at `76e33a06a85d4e5108a59f2aac92070df70e51de` and Vive at `c76bca19f514173bc23c586e69dd2cda792f1247`. The five substitutions cover LIKE, ordinary limit, LWW merge, ascending storage-key varints and cursor pagination. The historical installer exports nine checked Rust procedures and applies its original five upstream patches. [Vive installer](https://github.com/vive-code-lang/vive/blob/c76bca19f514173bc23c586e69dd2cda792f1247/ports/defradb/port.py) · [Replication fixture](https://github.com/vive-code-lang/vive/blob/c76bca19f514173bc23c586e69dd2cda792f1247/ports/defradb/tests/http_replication.py) · [Rust76 source](https://github.com/sourcenetwork/defradb.rs/tree/76e33a06a85d4e5108a59f2aac92070df70e51de)

## Build and run

Start at the root of a Vive Git checkout containing the recorded revision. A shallow checkout can fetch it with `git fetch origin c76bca19f514173bc23c586e69dd2cda792f1247`. Install Lean 4.19.0, Cargo, a native C/C++ toolchain and `protoc`. Cargo needs its locked dependencies in its local cache or access to their upstream sources. The build driver fetches Rust DefraDB from the public repository unless you supply an existing Git checkout with `--rust-repo`.

```sh
./benchmarks/bench study defradb-rust76-http-replication -- \
  --cache /tmp/vive-rust76-replication --prepare-only --out /tmp/rust76-build.json
./benchmarks/bench study defradb-rust76-http-replication -- \
  --cache /tmp/vive-rust76-replication --out /tmp/rust76-replication.json
```

Preparation builds the recorded `nativeRust` with Lake and builds both Rust applications with `cargo build --locked --profile super-dev -p cli --bin defra`. Both use the upstream default features. Supply `--native-rust` to reuse an issuer built at the recorded Vive revision, or `--cargo-target` to reuse a dedicated Cargo target directory. The ordinary command can also perform preparation on an empty cache. For two previously built CLIs, pass `--original /path/to/defra-original --candidate /path/to/defra-candidate`. The [index study](../README.md#create-and-reopen-an-index) can reuse these two builds from the same cache.

## Read the result

Open `/tmp/rust76-replication.json`. Its `programs` field identifies each binary by version and size. The `directions` array has four entries with the writer, replica, returned frame and elapsed wall nanoseconds. Each interval includes node startup, HTTP requests, peer replication, convergence and shutdown. The marker `all_four_replication_directions_verified` means every returned frame matched the [saved expectation](original.json). [Driver](run.py)

## Recorded result

The two restored historical x86-64 Linux executables measured 294,217,464 and 294,221,600 bytes. The untouched original operator reproduced its 1,023-byte JSON output in 7.025 seconds. The registered command verified all four directions in 6.876 seconds. [Historical result](original.json) · [Measured runs](qualification.json)

The public-source build issued the nine procedures and applied the five patches in 0.044 s. The two locked Cargo builds took 600.571 and 101.792 s, producing 294,185,112- and 294,189,376-byte CLIs. A prepared run took 6.149 s and matched the same complete frame in all four directions. All four ELF comments identify rustc 1.99.1 and LLD 23.1.1, while all four applications advertise `1.98 linux/x86_64` in their version response. The feature-matched full database deployment remains an unimplemented acceptance workload.
