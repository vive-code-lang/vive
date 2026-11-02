# Borrowed FLAC CRC and container header instructions

These studies count guest instructions inside the original `profile_region` call. The FLAC entry passes an encoded packet and a checked range to CRC8 or CRC16. The header entry invokes one APNG frame-control check, MOV sample-to-chunk entry read or OpusHead check. The operator reads the files before entering the marker. It verifies the returned CRC or every header result and untouched output word after the call.

```sh
./benchmarks/bench study ffmpeg-flac-borrowed-crc-instructions
./benchmarks/bench study ffmpeg-borrowed-header-instructions
```

The Linux source builds use Lean/Lake 4.19.0, Rust 1.99.1, Clang/Clang++ 18, GCC/G++ 13 and Valgrind. Use a Vive checkout with the named Git history. `--repo PATH` can supply that history to an extracted checkout. Use `--cache DIR` to retain issuers and linked programs and `--artifacts DIR` to retain each raw counter file. The original captures used Rust 1.99.1. The receiver asks Rustup for that toolchain, or accepts an explicit `--rustc PATH`. The 13 FLAC frames and four header files in this directory are complete fixtures for these operations.

The CRC default counts the original 12 encoded packets four times each on the table, corrected, independent Rust and Clang++ programs. The header default counts four MOV entries from two atoms 1,024 times each on the parent, corrected, independent Rust and Clang++ programs. Each default launches four marked processes. On the prepared Xeon they took about one second apiece. `--prepare-only` builds the selected products. `--check-only` exercises the complete calls without Valgrind. `--regrade` reads the recorded observations.

```sh
./benchmarks/bench study ffmpeg-flac-borrowed-crc-instructions -- --full --expect-original
./benchmarks/bench study ffmpeg-borrowed-header-instructions -- --full --expect-original
./benchmarks/bench study ffmpeg-flac-borrowed-crc-instructions -- --edition shipping --full
./benchmarks/bench study ffmpeg-borrowed-header-instructions -- --edition shipping --full
```

## Original programs and inputs

Three original captures contained 56, 52 and 14 physical instruction profiles. Across them, 80 measured CRC8 or CRC16 and 42 measured a header operation. Both generic x86-64 and x86-64-v3 were measured. The CRC operator made 12,160 calls over twelve FFmpeg-encoded frames and the 15-byte RFC example. The header operator made 157,696 calls over six APNG frame-control records, four MOV sample-to-chunk entries and one OpusHead. The manifests retain each offset, frame size and expected value. [RFC 9639, Appendix D.1](https://www.rfc-editor.org/rfc/rfc9639.html#appendix-D.1)

The CRC roles include the checked scalar Rust exporter at `91dda59d`, the table exporter at `5b9ac38c`, the shared read window at `fb231fd0`, terminal refusal at `7364d65a` and its correction at `6fb2a1b0`. The header roles start at the table-era parent and follow the same three read-window policies. The independent Rust, Clang++ and GCC++ programs use the original author’s source. The FLAC panel also runs the checked C export from `5b9ac38c` under Clang and GCC. All five issuer revisions are public ancestors of the frozen after compiler. The retained finite inputs passed the provisional terminal policy. Its correction preserves a preceding nonreturning call when a later short read fails. [Read-window correction](https://github.com/vive-code-lang/vive/commit/6fb2a1b0f8f258f5ca0bc5986db5965a404c3eed)

All 122 fresh instruction counts reproduced the originals. All 42 stored C/Rust unit comparisons were byte-identical, and all 34 linked program roles reproduced the recorded object text, applicable read-only data and export extents. A second complete run with Rust 1.88 reproduced 72 of the 122 instruction counts and all returned values. The 44 C/C++ counts stayed identical under the Rust toolchain control. [Original observations](original.json.gz) · [Source-built qualifications](qualification.json.gz)

## Frozen compiler comparison

The before compiler is `b5df8260c` and the after compiler is `c6014b6e7`. Each uses the port and standard library graph admitted at its own revision. The before compiler accepted all ten historical C/Rust export requests. The after compiler rejected that graph at its old import form, and the before compiler rejected the newer source form. Both matching source/compiler pairs accepted all ten requests. The 72 shipping profiles use the same 13 FLAC frames and four header files as the originals. All 22 matched before/after instruction pairs were equal, and all six corresponding complete executable files were byte-identical on this host. [Source admissions, programs and individual measurements](qualification.json.gz)

On generic x86-64, the original scalar checked CRC16 used 225.151 instructions per encoded byte. The table version used 6.764 and the corrected Rust window used 3.146. The independent Rust and Clang++ programs used 3.012 and 3.138. The frozen C export under Clang used 6.770. Removing only the nine per-byte bounds branches already implied by the accepted range reduced its 268,144-byte marked run from 1,815,384 instructions to 843,304. Clang++ used 841,344. Removing only the separate table-index fallback reduced the count by 632. These controls keep the original marker, input bytes, ABI and returned CRC. The qualification includes their separate admitted and refused boundary cases.

The corrected Rust header used 75.667 instructions per APNG call, 38 per MOV call and 44 per OpusHead call. Independent Rust used 63.667, 38 and 44, while Clang++ used 77.833, 37 and 42. Combining the two terminal APNG flag reads reduced the checked program by one instruction per call. Grouping the six fitted rectangle guards left the count unchanged. An instruction-address trace accounted for all marked instructions. Six of the twelve extra instructions per APNG call were three additional register saves and restores. On the 13-byte RFC CRC16 span, checked Rust used 168 instructions per call and independent Rust used 115, with six extra saves and six extra restores in the checked trace. The complete opcode counts preserve the remaining arithmetic, address and branch differences. [Marked source controls](qualification.json.gz)
