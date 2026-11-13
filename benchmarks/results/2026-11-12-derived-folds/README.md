# Deriving a byte fold from checked bit operations

On Apple M5 Max the authored CRC now runs at the speed of the portable Core stdlib. Both use a portable byte-table algorithm. The Surface file, Core bindings and calling convention are unchanged. The algorithmic rewrite is enabled on the same compiler used for the disabled arm. [Implementation](https://github.com/vive-code-lang/vive/commit/14fd885b258290328697970328004ef6d382115a) · [Authored program](../../../surface/tests/algorithms/crc32/candidate.vive) · [Raw observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/derived-byte-folds-20261112.tar.gz)

## Execution time

| Bytes | Surface disabled | Surface enabled | Core bit loop enabled | Portable stdlib | Paired speedup |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 63 | 5.833 | 0.243 | 0.244 | 0.255 | 24.1× |
| 1,472 | 6.215 | 0.230 | 0.229 | 0.246 | 27.1× |
| 65,536 | 6.128 | 0.228 | 0.227 | 0.227 | 26.8× |

Units are ns/byte. Each size uses 24 counterordered blocks after calibration on a common input tape. The 12-block study also includes portable C++ and Rust, and explicit native providers. All arms check against a polynomial oracle before timing. The parent M5 study measured 6.111 ns/byte for the original Surface implementation on 64 KiB. The ablation uses `--without derived-folds`, preserving operations, other passes and the native ABI.

The linear byte map expresses one update as `(state >> 8) ^ table[(state ^ byte) & 255]`. The compiler derives the coefficients by propagating bits through the checked region, including the counter, joins, checked read and branch arms. The original lookup-table recognizer and the new producer share the existing linearity certificate and block-table kernel. The complete-exit path handles remaining bytes with the one-byte table; where scratch may be observed, the original table matcher can still reserve a scalar replay. Unknown nonlinear transfers, effects or observable intermediates retain scalar behavior. The existing Lean algebra proves the block decomposition for an admitted linear table. The new checked-region abstract interpreter and C rendering are executable compiler code outside that theorem.

## Compiler time and footprint

| Export | Vive disabled, ms | Vive enabled, ms | Clang disabled, ms | Clang enabled, ms |
| --- | ---: | ---: | ---: | ---: |
| Authored Surface export | 29.08 | 29.78 | 42.77 | 47.48 |
| Handwritten bit-loop export | 29.80 | 30.83 | 50.67 | 58.12 |
| PNG row control | 32.75 | 33.16 | 83.02 | 82.80 |

Vive is a fresh `nativeC export` process from Core text through C emission. Clang is a separate `clang -O3 -c` process. The clocks cover 32 paired observations after warm-up. Surface frontend launch and artifact linking are outside both clocks. Native text in the authored M5 library grew from 256 to 460 bytes; its 4,096 immutable 32-bit entries occupy another 16,384 bytes. A size build emits the original arithmetic. The same C compiled to arm64 and x86-64 assembly with Clang 21.0.0, with the tables present at `-O3` and absent at `-Oz`. Only M5 runtime was measured.

Held-out cases use CRC-32C and a different 16-bit feedback mask, exchanged operands, full-width seeds (including high-state fallback), seven rounds, a live scratch result, a byte-dependent refusal and nonlinear addition. All seven native cases passed an independent bit-serial oracle on eight lengths and four seeds. The 18 frozen Surface cases passed in both lowering modes against Reference and native; they include invalid windows and two scripted refusing providers. The ordinary loop suites and optimizer replay tests passed. The invariant enabling the transformation is the entire state transition, including any effects observable on the exit.

```sh
./dev check loops
./benchmarks/bench study surface-crc32
python3 scripts/artifacts.py restore derived-byte-folds --from release
```
