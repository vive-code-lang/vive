# Prepared octet appends and structural map histories

The three studies rebuild the checked and Rust actors that produced 1,832 instruction observations in 23 original directories. The string actor prepares its owners, then measures one append, scalar push or capacity reservation and the public length and capacity reads. It copies the complete result and releases the owners after the mark. The map actor measures construction, insertion, lookup, ordered removal, answer writes and destruction. Its caller checks the complete guarded answer frame after the mark. [Original arguments, outputs and counters](original.json.gz)

| Command after `./benchmarks/bench study` | Original measured inputs | Bounded default |
| --- | --- | --- |
| `stdlib-octet-append-instructions` | 652 Vive/Rust marks across 12 source panels. Eleven panels have 18 range appends, eight scalar pushes and two reservations. The contiguous octet prototype has 18 range appends. | A 4,096-byte range, U+0800 with requested capacity seven, and a growing reservation |
| `stdlib-octet-append-alignment-instructions` | 1,152 Vive/Rust marks across nine source panels. Each copies 65,528 bytes at all 64 source and destination offset combinations. | A prepared 65,536-byte source with destination prefix three and source offset five |
| `stdlib-octet-map-history-instructions` | 28 Vive/Rust marks across two editions of seven complete hash and ordered map histories, including empty, ascending, reversed, permuted and repeated keys. | 16 ascending keys and 32 lookups |

Three earlier directories add 168 physical observations. The direct byte-boundary and checked-copy programs match their later generated C, object text, complete executables, 56 output frames and 56 instruction counts. The first typed-string program produces the same 56 frames as its successor. Its Rust counts and ten checked counts agree. The other 18 checked values come from a different generated program. [Earlier source and counters](earlier.json.gz) [Physical product comparisons](qualification-linux.json)

## Run the source studies

Use x86-64 Linux with Valgrind, Clang and Clang++, GNU binutils, Rust and the pinned Lean toolchain. The original Linux reissue used Clang 18.1.3 and Rust 1.88.0. The source builder can reuse the same cached issuers and programs across all three commands. The repository's Git history supplies the ordinary source revisions. The packed-word trial uses its recorded patch over the original packed parent. [Source builder](prepare.py) [Packed-word source delta](../packed-append.patch)

```sh
export CC=clang-18 CXX=clang++-18
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
export VIVE_OCTET_IR_CACHE=/tmp/vive-octet-ir

./benchmarks/bench study stdlib-octet-append-instructions
./benchmarks/bench study stdlib-octet-append-alignment-instructions
./benchmarks/bench study stdlib-octet-map-history-instructions

./benchmarks/bench study stdlib-octet-append-instructions --all --jobs 2
./benchmarks/bench study stdlib-octet-append-instructions --earlier --all --jobs 2
./benchmarks/bench study stdlib-octet-append-alignment-instructions --all --cohort shipping
./benchmarks/bench study stdlib-octet-map-history-instructions --all --panel octet-map-cost-r2
```

Each default runs the historical checked program, the corresponding Rust program, an independent Clang++ control and the same library source through both frozen Core compilers. `--all` selects every registered argument and source panel for that command. `--panel` selects one recorded directory. `--cohort historical` runs the original compiler and both language controls. `--cohort frozen` runs the two frozen compilers on the held library, while `--cohort shipping` runs each frozen compiler with its own standard library. The post-unification compiler makes storage implicit. The source builder removes the retired `import storage` directive from the reachable historical files for that compiler and records the affected paths. [Recorded source adaptations](qualification-linux.json)

`--raw-dir` retains a fresh Callgrind profile for each actual actor and argument list. `--out` writes JSON or compressed JSON. The measurements use the collected `totals` field. The earlier R2 map script read the stopped `summary` field and published 14 zeros. R3 corrected that reader. The two original sets of 14 profiles contain positive totals and their complete checked/Rust images agree byte for byte. [R2 and R3 fields](original.json.gz) [Reissued counts and complete frames](measurements.json.gz)

## Controls and owner checks

The original Rust program calls `String::push_str`, `String::push` or `String::reserve`. The checked output is graded against the same complete destination and poisoned suffix. For the early Rust observers that retained a digest, the receiver also links the later bytewise checker and executes it outside the measured region.

Clang++ uses the maintained `std::string` range append and separate scalar and reservation operations. Its public capacity can differ from Rust's, particularly for the inline buffer. The observer grades every output byte and the untouched suffix and records each public final capacity. Its default resolves libstdc++ symbols before the mark. `--cohort clang++ --cpp-binding lazy` selects the first-call binding control. The map comparison uses an independent `std::unordered_map` with the original word hash and a `std::map`, and must produce the same insertion flags, lookup values and ordered removals as the Rust and checked actors. [Range append](../append_string.cpp) [Scalar and reserve control](append_controls.cpp) [Map control](map_control.cpp)

The six-input append region, seven-input wrapped map region and append link-placement clocks retain their own measurements. The original instruction histories here identify which work fell inside the prepared operation and which work depended on the byte alignment or standard-library implementation. The existing append and structural-key map issues cover those scopes. [Append clocks and region controls](../README.md) [Append issue #137](https://github.com/vive-code-lang/vive/issues/137) [Map issue #138](https://github.com/vive-code-lang/vive/issues/138)

## Linux measurements

The source reissue regenerated all 18 historical C units and all 16 append object text sections byte for byte. Across the primary and earlier panels, the 2,000 rebuilt checked and Rust executions matched every original output frame. Of their instruction counts, 938 matched exactly. All 1,062 differences came from glibc's `__memcpy_avx_unaligned_erms`, ranging from 32 fewer to 48 more instructions. Reopening the retained binaries reproduced 950 counts exactly and showed the same library attribution. [Complete source, held and function-level observations](measurements.json.gz)

The frozen compilers agreed on 950 of 1,000 held-library inputs. The differences include the earlier packed typed-string program, where the 65,536-byte unaligned reserved append fell from 811,085 to 761,935 instructions, and all seven map histories. The complete shipping sources agreed on all 92 string inputs. For 16 ascending map keys the checked count fell from 14,389 to 14,141, compared with 16,562 Rust and 21,118 Clang++ instructions. For 4,096 insertions cycling through eight keys it rose from 934,779 to 948,269, compared with 731,655 Rust and 627,198 Clang++ instructions. [Shipping and fixed-source results](qualification-linux.json)

All 1,000 supplemental Clang++ runs matched the result bytes and guards. Its public final capacity also matched Rust on 888 inputs. In the source-matched scalar U+0800 growing control, eager resolution reduced Clang++ from 1,238 to 124 instructions. The regular benchmark commands took 2.98–3.00 seconds for 15 append profiles, 1.09–1.18 seconds for five alignment profiles, and 1.09–1.12 seconds for five map profiles in two warm runs on the Xeon. [Bounded commands, complete source products and binding controls](qualification-linux.json)
