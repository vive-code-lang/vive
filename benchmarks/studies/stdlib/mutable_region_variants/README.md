# Mutable endpoint and short-chunk instruction counts

`./benchmarks/bench study stdlib-mutable-disjoint-endpoints` runs two 17-word first/last splits and a nested two-range reversal. Add `-- --full` for the 34 original geometries and 68 Vive/Rust measurements. The first and last forms grant a singleton and its disjoint remainder to an ordered visitor. The 24 whole-buffer/interior-child geometries also occur in the earlier disjoint caller, where the measured programs have different instruction counts. The ten endpoint geometries use lengths 0, 1, 17, 4,096 and 65,536.

The two original endpoint source stages, `25a618972` and `5e2de8115`, have identical generated C, 261,067 bytes of identical linked executable text and the same 68 full output/count pairs. One fresh source-built program reproduces both. At 4,096 words, first and last split cost 3,674 and 3,671 guest instructions in Vive versus 3,158 and 3,157 in Rust. At 65,536 words those counts are 57,434 and 57,431 versus 49,238 and 49,237.

`./benchmarks/bench study stdlib-mutable-chunk-short-boundary` runs two original fixed-width cases. Add `-- --full` for all 14 geometries and 28 Vive/Rust measurements at 4,096 and 65,536 words. Source `ca61b4da0` consumed the final short chunk when the cursor reached its boundary. The mark includes constructing, advancing, reversing and closing the chunk traversal. At 65,536 one-word chunks this implementation used 2,359,338 instructions, versus 1,048,605 in Rust. The separately registered later fixed-width control used 2,097,195. Their full parent digests agree.

The original source-host programs and traces were retained in the R010 `mutable-slice-endpoint-ownership` and `mutable-chunks-public-b1` packets. The endpoint compiler's 443 source/runtime inputs match public `1602e5f11`, and the fixed-chunk compiler's 413 inputs match public `63801bd0f`. The private source graphs use the original program bytes and publicly reachable equal files. Both fresh C exports matched the archived programs byte for byte.

Cold preparation uses Linux x86-64-v3, Lean 4.19.0, Clang 18, Rust 1.88 and Valgrind 3.22. `--issuer-core` accepts an existing build of the matching compiler, and `--raw DIRECTORY` saves the physical Callgrind files and process outputs. [Historical roles and source paths](sources.json) · [Original counts and digests](original.json.gz) · [Fresh qualification](qualification-linux.json)

The retained Vive and benchmark source uses the project's Apache 2.0 license with the LLVM exception. [Project license](../../../../LICENSE) · [Notices](../../../../NOTICE)
