# Named DefraDB policy through the Rust ABI

The source-built historical issuer reproduced the inline and shared forms of a DefraDB policy that checks both an array stream and its document stream. In each form the two original Rust callers occupied 154 bytes for the composed export and 131 bytes for the split caller. These sizes refer to the two linked dynamic symbols. [Commands, original product matches and observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/named-rust-peer.json.gz)

| Product in each lowering mode | Bytes |
| --- | ---: |
| Generated array Rust module | 5,594 |
| Generated stream Rust module | 1,306 |
| Generated composed Rust module | 7,560 |
| Composed C control | 7,370 |
| Linked `rust_composed` wrapper | 154 |
| Linked `rust_split` wrapper | 131 |

The study builds `nativeRust` and `nativeC` from public Core `c0364581`, then issues the actual named Surface modules from `4cbe835bf` and the original composed checked client. Rust 1.99.1 compiled each original caller with O3, one codegen unit and aborting panics. All 14 generated Core, Rust and C products matched the original bytes. The complete grid ran 450 independent inputs per mode with both Rust callers and the Clang/GCC C callers, giving 1,800 calls on each side of the ABI. The 290 refused inputs per mode preserved the output sentinel in every caller.

The bounded selector runs 24 inputs per mode. On the qualification Xeon the clean historical compiler build took 311.635 seconds. The source-prepared bounded and full commands took 0.888 and 0.655 seconds. `--cache` retains the issuer. `--reference-products` can additionally compare to the original external product directory. [Study entry](../../studies/surface/named_rust.py)

```sh
./benchmarks/bench study surface-named-rust-peer-artifacts
./benchmarks/bench study surface-named-rust-peer-artifacts --original
```
