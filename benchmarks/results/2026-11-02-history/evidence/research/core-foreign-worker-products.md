# Foreign-worker products and checked packet copies

Each of four Core compilers produced the original eight-export WavPack format archive, the HTML and CID objects, the owned-buffer caller and 12 symbol-collision hosts. Every compiler passed all 1,000 owned-buffer histories and 768 collision calls. The original foreign-prototype change (`11e8149bb` to `7288110a8`) kept all 23 objects, both headers, the archive and all 13 linked hosts byte-identical. Seventeen generated C files changed.

Before and after unification (`b5df8260c` and `c6014b6e7`), 21 of 23 objects, both headers and all 13 linked hosts remained byte-identical. The 17,778-byte WavPack archive grew to 17,986 bytes. All 208 added bytes came from the packet-prefix object. HTML conversion grew by 80 text bytes. Restoring the checked disjoint-copy guard in the current generated C reproduced the complete earlier `.text` bytes in both objects. [Issue #87](https://github.com/vive-code-lang/vive/issues/87)

| Complete exported object | Before text (B) | After text (B) | Current C with copy guard (B) |
| --- | ---: | ---: | ---: |
| WavPack `wv_file_packet_prefix` | 136 | 344 | 136 |
| HTML subtitle conversion | 5,765 | 5,845 | 5,765 |

The WavPack function copies an exact 32-byte header into a disjoint caller buffer after checking room for the requested payload. Each of the eight implementations passed 201 independent content and refusal checks, including overlapping, null and wrapping address ranges. Clang C++ 18.1.3 emitted 83 text bytes and rustc 1.97.1 emitted 93. The separate rustc 1.75 control emitted 86. These observations measure compiled footprint.

| Entry control after restoring the copy guard | Text (B) |
| --- | ---: |
| Existing checked entry | 136 |
| Test the fixed header and payload shape first | 103 |
| Reuse validated span endpoints for the overlap check | 147 |
| Test the shape first and reuse the endpoints | 94 |

Early shape admission makes the source extent a known 32 bytes before physical range checks. Reusing the endpoints then avoids computing a second overlap relation. [Issue #239](https://github.com/vive-code-lang/vive/issues/239) The complete HTML object exercises the restored copy at compile time. The separate packet-prefix controls exercise the WavPack export directly.

Run the original four products with `./benchmarks/bench study core-foreign-worker-products -- --stock-core STOCK/core --trial-core TRIAL/core --before-core BEFORE/core --core AFTER/core --full`. Use `--copy-control` with the two selected unification issuers to compile and exercise the matched C++/Rust and checked-entry variants. The full report retains file, text, rodata and per-section sizes for all 248 artifacts and the byte-equality names for both issuer pairs.
