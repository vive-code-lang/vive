# UTF-8 iterator performance

The checked export constructs an owning string from validated bytes, borrows its full range, walks the requested cursor and writes each result into a caller-provided destination. Character-index iteration writes the original byte offset and Unicode scalar. Character and byte iterators write the value with an unused index field. Every record is 16 bytes. The character stream can read from the front, back or alternating ends. [Checked export](../../../../core/bench/utf8-iter/client.vive)

The instruction study counts the whole export and then the `char_stream` or `byte_stream` it called. It verifies the whole-call edge against the independently marked loop. The original, both-ends ASCII trial and reverse-only ASCII shortcut all use issuer `07792f6d`. The 36 inputs cross 4,096 or 65,536 ASCII or mixed bytes, three traversal directions, and `char_indices`, `chars` or `bytes`. Rust 1.88 and Clang++/ICU 74.2 emit the same records. The byte-by-byte check also compares the returned count and the unwritten destination tail on empty and 16-byte inputs. [Original counted results](../../../../core/bench/utf8-iter/results/instructions.tsv)

The elapsed study measures complete requests on eight 65,536-byte input and traversal combinations. The driver allocates and fills the input and destination before the timed batch. It sums the number of records inside the clock and verifies every emitted record through a digest after the clock. The selected Vive program is compared with its earlier source, Rust and ICU at two link placements 32 bytes apart. The original 924 children include 96 calibration runs, 414 attempted pairs and 384 admitted pairs. [Original elapsed results](../../../../core/bench/utf8-iter/results/elapsed.tsv)

Run from the repository root on x86-64 Linux with Lean 4.19.0, Clang/Clang++ 18, Rust 1.88.0, Valgrind and ICU 74.2 development headers. The source builder reads the public Git history and caches the compiler and provider objects.

```sh
export VIVE_UTF8_ITERATOR_CACHE=/tmp/vive-utf8-iterator
./benchmarks/bench study stdlib-utf8-iterator-instructions
./benchmarks/bench study stdlib-utf8-iterator-clocks
./benchmarks/bench study stdlib-utf8-iterator-instructions --size 65536 --shape ascii --direction reverse --iterator char_indices --treatment all --out /tmp/utf8-reverse
./benchmarks/bench study stdlib-utf8-iterator-instructions --check-only --all --treatment all --jobs 8
./benchmarks/bench study stdlib-utf8-iterator-instructions --all --treatment all --jobs 8 --out /tmp/utf8-iteration
./benchmarks/bench study stdlib-utf8-iterator-clocks --regrade-only
```

The counter default measures one 4 KiB mixed reverse character-index input on three providers. With `--out`, the treatment directory contains a separate Callgrind file for each role, input and region, alongside `paired.tsv`. Use `callgrind_annotate --inclusive=no FILE` to inspect where the instructions ran. The clock default runs short ASCII reverse pairs in both placements. To replay all historical timed blocks, add `--all --original-order --cpu N --sibling M --min-cpu-wall 0.98 --out /tmp/utf8-iterator-clocks.json` using an idle physical core and its parked SMT sibling. A second balanced schedule uses `--all --archived-batches --blocks 4 --seed 632184`.

On the historical 65,536-byte ASCII reverse-index walk, the selected shortcut reduced the inner loop from 3,932,194 to 3,276,834 instructions. Rust used 1,769,500 and ICU used 2,031,638 on the same records. In Vive, the changed path reads the last byte and directly constructs the scalar when that byte is ASCII. The mixed forward loop rose from 2,465,826 to 2,510,882 instructions. The original and all three reissued counter treatments are available alongside the physical timings. [Qualification](qualification.json) · [Cursor traversal issue #134](https://github.com/vive-code-lang/vive/issues/134)

On the Xeon host, the cached default took 0.30 seconds for the clock and 1.49 seconds for the instruction counts. All 648 counts across the three source treatments took 31.96 seconds with eight workers. The 384-pair original clock schedule took 109.87 seconds. Starting the default instruction study with an empty compiler and product cache took 138.28 seconds. Use the original call counts when applying the 0.98 child CPU/wall cutoff. [Qualification](qualification.json)
