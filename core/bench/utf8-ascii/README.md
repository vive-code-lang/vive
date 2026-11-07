# ASCII operations on checked UTF-8

The borrowed queries test an entire view for ASCII and compare two views under ASCII case folding. A non-ASCII byte retains its original value. The mutable view takes the string until the caller finishes the view. Its case conversions preserve byte length and UTF-8 boundaries.

From the repository root, run the following with a built Core issuer, Clang, Rust 1.88 and Lake on the path. Set `CC` and `RUSTC` to the selected compilers.

```sh
python3 core/bench/utf8-ascii/check.py "$PWD/core" /tmp/vive-ascii-views
python3 core/bench/utf8-ascii/mutate_ownership.py "$PWD/core" /tmp/vive-ascii-ownership
```

Select `--case borrowed` or `--case mutation` for one cohort. The Rust controls provide expected byte contents for borrowed windows and exclusive mutations. Native and Reference replays check the original buffers, refusal paths and owner release. The Lean arithmetic checks cover one packed-word case conversion and ASCII folding. [Text coverage](../../std/coverage/TEXT.md)
