# Provenance and curation

These are historical Opus-authored experiments recorded on 2026-11-04 UTC and subsequently curated by an independent reviewer. The first-pass experiments and round-two results are distinct. The full research reports, private conversation and final-review machinery are not copied into this packet. No file from a build directory was read, copied or deleted during curation.

| Tool/profile | Recorded pin and scope |
|---|---|
| First-pass Rust E1/E3/E4/E7/E9 | `rustc 1.98.0`, commit `88d9e12ae178fab0fb5cc050a94da85685d449ea`, commit date 2026-08-18; LLVM 22.1.8; host `x86_64-unknown-linux-gnu` |
| Round-two Rust R1/R2/R4 | Separately recorded runs of the above and `rustc 1.87.0`, commit `17067e9ac6d7ecb70e50f92c1944e545188d2359`, commit date 2025-05-09; LLVM 20.1.1; same host. Historical `stable` meant 1.87.0 then, not an enduring pin |
| C/C++ | Clang 18.1.8, target `x86_64-pc-linux-gnu`; GCC 14.2.1 20240910. Exact upstream source commits were not recorded |
| LLVM tools | Rust 1.98 llvm-tools, version `22.1.8-rust-1.98.0-stable`. E2 explicitly uses these tools on Clang 18 bitcode for its Clang LTO path; E5 similarly combines Clang emission and LLVM 22 analysis |
| Native symbol/disassembly tools | GNU objdump 2.43.0 is recorded; llvm-objdump 22.1.8 is recorded. Do not infer unrecorded `nm`/`readelf` version output from those entries |
| Go E6 | `go1.26.1 linux/amd64`, local toolchain and isolated cache settings in historical scripts. Functional builds failed; package/client fallback is compile-only |
| E4 foreign targets | Clang: x86-64 Linux, AArch64 Linux, RISC-V Linux, wasm32. Rust: x86-64 Linux, AArch64 Darwin, x86-64 Windows MSVC, wasm32. IR/assembly emission only; no foreign linking/execution |

The supplied [version receipt](experiments/env/versions.txt) and [R1 version/command log](experiments/round2/r1_footprint/raw/run.log) retain the exact recorded detail. The historical version receipt's availability notes describe that study, not current installed tools. No Swift, Mojo or OCaml execution is represented.

Authored experiment sources have no claimed Git commit. Their original SHA-256 hashes are recorded individually in `CURATION.json`. They are independent literal controls, not builds of a particular Vive compiler revision. Expectations retain the author's predeclaration statements, including R4's explicitly later addendum. Neither file timestamps nor this curation establish an independent preregistration attestation.

Curation transformations are limited and individually recorded:

- Supplied temporary-workspace paths become literal `$EXPERIMENT_ROOT`; local Rustup, Go and Vive installation prefixes become `$RUSTUP_HOME`, `$GOROOT` and `$VIVE_ROOT` where present. These are inert provenance placeholders. Flags, values, errors, addresses and symbol/instruction text are unchanged.
- Historical report filenames gain `.historical`; historical shell/Python scripts gain `.txt`. No executable replay is offered. The two E3 lifetime-UB sources become inert `.cpp.txt` files under `invalid-evidence`, with their original source bytes preserved.
- Each full E1 nm/relocation receipt and E9 relocation receipt has one lossless gzip representation (`mtime=0`), without an additional uncompressed copy. The byte-identical B1 and B5 nm receipts share the B1 gzip payload; `CURATION.json` maps both original source records and hashes to it. Small per-configuration stdout files retain their distinct historical receipt identities. Existing selected assembly is retained whole; no new disassembler was invoked.
- Every other supplied text file is retained, including empty files, failed attempts, expected diagnostic misses and old interpretations. Build files are excluded. Compiler-generated IR/assembly and original notices remain evidence, not newly authored source or a new measurement.

The project license and applicable attribution are included. No compiler/runtime binaries, tool caches or third-party documentation/source archives are redistributed. The candidate inventory is verified by hashes and text inspection only; none of the experimental sources or historical runners was compiled or executed during curation.
