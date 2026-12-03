# Prepared UTF-8 operations

Choose a table below to count instructions in an operation on an already constructed string. To time conversion from an owned byte buffer through the maintained native suite, use `./benchmarks/bench list stdlib-utf8-owned-mixed` and the [suite guide](../../../README.md).

These six studies reproduce 32 published input profiles and 93 instruction counts. They build the original Vive exports and their Rust and C++ controls, prepare the strings, then count instructions between the original Callgrind markers. Input construction, output copying and destruction happen outside that interval. [Append and search tables](https://github.com/vive-code-lang/vive/blob/c09c88dba316a1b954e4d1c52b47dbc199e76e29/core/bench/utf8-mutate/README.md) · [Ownership table](https://github.com/vive-code-lang/vive/blob/3df39c6448f7082c0f718d6d5d904fb2950230ff/core/bench/utf8-owned-bytes/README.md)

| Study suffix | Prepared inputs | Controls |
|---|---|---|
| `append-range` | Four aligned or shifted 64 KiB appends, reserved or growing | Earlier Vive, checked range, Rust |
| `word-buffer` | The four appends, a 4 KiB reserve and two scalar pushes | Checked range, word buffer, Rust |
| `find` | Five forward or reverse searches, including a periodic miss and a pattern with both discriminator bytes present | Vive, C++ `string_view`, Rust `str` |
| `split` | Five empty, dense, overlapping, late or absent delimiters | Earlier Vive, C++ and Rust |
| `cached-pattern` | Four 8 KiB split or match-index traversals with one- or three-byte patterns | Earlier Vive, cached Vive, C++ and Rust |
| `owner` | Three 64 KiB consuming conversions and four independent tail operations | Vive and Rust `String` |

Run from a Vive clone containing the commits in [profiles.json](profiles.json). Use Linux x86-64 with AVX2, Lean 4.19.0, Clang and Clang++ 18, libstdc++, Rust 1.88.0, and Valgrind with development headers. A bounded study selects one representative input by default. `--full` selects every input in that table.

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
python3 benchmarks/studies/stdlib/utf8_marked/run.py --table find --list
python3 benchmarks/studies/stdlib/utf8_marked/run.py --table find
python3 benchmarks/studies/stdlib/utf8_marked/run.py --table find --case find-periodic-both-present-16384-127
python3 benchmarks/studies/stdlib/utf8_marked/run.py --table owner --full --check-only
python3 -I -S benchmarks/studies/stdlib/utf8_marked/run.py --full \
  --output /tmp/vive-utf8.json --artifacts /tmp/vive-utf8-traces
```

The cache holds the three frozen compilers, their runtime headers and seven linked workloads. Set `VIVE_UTF8_MARKED_CACHE` to reuse a prepared directory. `--repo` selects the source clone and `--build-jobs` sets the number of concurrent compiler builds. The append and search drivers check complete output bytes. Ownership checks reproduce the original status and digest of every destination byte. `--check-only` also compares the complete owning destination, including its untouched suffix, directly against the original Rust control.

On a Xeon Platinum 8573C, a cold public source build took 78.63 seconds and the ensuing full count took 2.44 seconds. With the programs cached, the six representative inputs took 1.09 seconds end to end and all 32 took 3.00 seconds. Every original frame matched when we reran the archived executables and in two independent source builds. Those runs reproduced 76, 77 and 90 of the 93 printed instruction totals exactly. The remaining differences came entirely from glibc's `memcpy`, `memchr` and `memcmp`, as measured from the original and replayed traces. [Per-input counts and symbol differences](qualification.json)

The cached cursor reduced the overlapping split from 1,686,321 to 452,860 Vive instructions. The periodic search with both discriminator bytes present still took 1,775,803 Vive instructions against roughly 504,300 C++ and 377,156 Rust. Owning ASCII conversion took 67,656 against Rust's 28,736, while repeated two-byte scalars took 385,072 against 688,179. The current search and owning-conversion issues carry the corresponding native measurements. [Checked search and delimiter traversal](https://github.com/vive-code-lang/vive/issues/135) · [Owning ASCII conversion](https://github.com/vive-code-lang/vive/issues/100)

The two original cursor source snapshots match all 16 input Git blobs in their respective public revisions. The original ownership issuer and baseline match the 419 compiler, runtime and earlier-validator files of public `7245d8e4a`. The compiler and source roles used in each table are recorded with their original revision where it differs. [Frozen roles and original witnesses](profiles.json)
