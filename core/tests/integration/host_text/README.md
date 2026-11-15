# Generic host text comparison

From the repository root, build the exporter with `make core-native-c`, then run
`python3 core/tests/integration/host_text/check.py`. A working Rust compiler is
also required.
The `core/tools/rust_host.py` driver emits C workers and their Rust bindings.
The host-integration Make target includes this test. Direct Rust outputs live in
a temporary directory and are removed after execution; no Cargo cache is used.

The independent driver compares complete bytes for 4,490 histories under both
the default `Host::INLINE_TEXT = false` and the opted-in policy: 8,980 observations.
It covers lengths 0–40 and longer fallback boundaries, unequal lengths in both
orders, a mismatch or NUL at every byte, and valid multibyte strings. Expectations
use complete equality rather than the generated chunk-selection algorithm.

The canonical host record is deliberately named `INLINE_TEXT`. Both the equality
fixture and a separate record without comparisons implement its escaped Rust
associated type. The latter catches name drift even when no policy constant is
generated. Canonical Core names and ordinary accessor spellings remain unchanged.

These finite checks establish neither getter purity nor a speed or size advantage.
