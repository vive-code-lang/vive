# Historical Rust stride lowering on Xeon

All three public source recipes reproduced the Rust emitted by the full historical Git trees. Each of two seeds ran 17 paired blocks on Xeon Platinum 8573C with Clang 18 and Rust. Each accepted window recorded zero busy ticks on the sibling hardware thread. Both generic and native builds checked the complete classification sum. The original 17-block experiment is retained separately.

Each cell gives the two fresh median nanoseconds per relation for generic code. The two largest inputs used only the final issuer and the periodic C++ control in the original experiment.

| Geometry | Counted strides | Cycle skipping | Run skipping | Periodic C++ |
|---|---:|---:|---:|---:|
| ratio-3 | 2,558.52 / 2,558.21 | 17.30 / 17.31 | 20.74 / 20.80 | 19.34 / 19.33 |
| ratio-97 | 2,320.12 / 2,317.87 | 223.31 / 223.02 | 20.80 / 20.81 | 19.33 / 19.33 |
| ratio-257 | 2,422.81 / 2,415.00 | 2,404.72 / 2,399.86 | 27.83 / 27.85 | 19.33 / 19.33 |
| ratio-257-period | 306.79 / 306.48 | 306.43 / 305.75 | 23.18 / 23.18 | 19.32 / 19.10 |
| ratio-257-prefix | 77.08 / 76.80 | 78.93 / 79.04 | 18.41 / 18.14 | 19.32 / 19.33 |
| ratio-4093 | 11,587.30 / 11,519.82 | 11,519.55 / 11,525.48 | 38.75 / 38.57 | 19.34 / 19.10 |
| nonintegral | 1,754.10 / 1,755.32 | 1,757.88 / 1,751.82 | 27.22 / 27.20 | 2,630.92 / 2,628.50 |
| single | 2,303.07 / 2,305.61 | 2,312.71 / 2,303.62 | 8.73 / 8.72 | 6.43 / 6.43 |
| shifted | 150.46 / 150.66 | 169.35 / 165.95 | 29.65 / 29.64 | 19.33 / 19.33 |
| four-trillion | — | — | 9.13 / 9.13 | 6.15 / 6.15 |
| billion-ratio | — | — | 31.04 / 30.67 | 19.17 / 19.17 |

At 257:1 and 4,096 rows, batching consecutive cursor steps cuts the median from about 2.40 µs to 27.8 ns. Periodic C++ completes the same relation in 19.3 ns. The registered CYUV studies measure where these grid checks occur in a real decoder and preserve the whole-frame denominator. The current public C-emitter study measures the corresponding shared checked-IR optimization target. [Current C-emitter issue](https://github.com/vive-code-lang/vive/issues/193) · [Full paired samples](geometry-results.json.gz) · [Original geometry results](original-geometry.json.gz).
