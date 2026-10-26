# Database vector-suite readiness

The retained Linux database vector-test executable completed its full default
target on 2026-10-25 PDT (2026-10-26 UTC): **255 passed, 0 failed, 16 ignored,
0 filtered out**. The [per-test result](defradb-vector-suite.json) accounts for
all 271 discovered identities exactly once. Earlier readiness work had run
only 50 selected tests from this executable.

This run covers the existing Rust database at
`76e33a06a85d4e5108a59f2aac92070df70e51de`, including its direct-host query
ordering overlay. The build owner traced that generated ordering body to Vive
`9e6f36f183d2add212a697a0722d27b619bd07bd`; public compiler replay
`2a9bd21d8715cb4523086bd3f50c03bc857d261c` reproduced the same body apart from
its leading comment. The executable was reused without rebuilding. It does
not contain the proposed Vive numerical implementation or the six later
Rust-hosted functional slices.

The build used Rust 1.99.1, Linux x86_64, the `super-dev` profile, default
`p2p`, `native` and `wasmtime-runtime` features, and the unchanged Cargo lockfile.
Execution used a copied binary in an isolated working directory:

```sh
"$VECTOR_TEST_BINARY" --list
"$VECTOR_TEST_BINARY" --list --ignored
taskset -c 20 "$VECTOR_TEST_BINARY" --test-threads=1
```

The run returned exit status zero after 330.40 seconds. This is test execution
time on a shared host, not a performance comparison. Raw discovery, stdout,
the original build receipt and the copied executable are retained with the
run. An SSH connection dropped during execution; the same remote process
continued and wrote the complete result without a restart.

The 16 ignored measurements remain unrun. Three require external corpus files
(two IVF real-corpus cases and K-means); twelve generate their own data; the
disk-cost case defaults to reading artifacts from an earlier build phase.
Several contain correctness assertions, so their ignored status must not be
counted as a pass. Their exact names and upstream reasons are in the result.

This establishes broader readiness of the existing Rust test environment for
the [planned compute port](../21-defradb-compute-port.md). It does not establish
Vive floating-point correspondence, training speed, complete database parity
or results for the ignored workloads.
