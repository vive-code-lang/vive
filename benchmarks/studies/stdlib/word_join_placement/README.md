# Word-join placement

The worker joins borrowed rows of 64-bit words with a borrowed separator. Each call returns a newly allocated buffer. The clock starts at the inner join and stops when it returns. Building the rows, reading every result word to verify its digest, and destroying the output happen outside that interval.

Run from the repository root. A warm bounded pass covers seven row distributions at both original link placements. The complete dedicated-edition clock took 3.84 seconds on the measured Xeon, including pilots and 84 admitted pairs. A cold build also prepares the historical Core issuers. Use a Linux x86-64 host with Clang 18, Rust, Lean 4.19 and GNU nm. The optional source intervention uses patch, and the instruction observer uses Valgrind. The recorded controls used Clang 18.1.3 and Rust 1.88.0.

```sh
./benchmarks/bench study stdlib-word-join-placement --events regrade
./benchmarks/bench study stdlib-word-join-placement --out /tmp/word-join-quick
./benchmarks/bench study stdlib-word-join-placement --case short-rows --original --out /tmp/word-join-short
```

The regrade checks every archived child’s stdout and digest, both arms’ call counts, pair admission, the reported quartiles and rounded arm medians. Its first schedule retains six unfinished no-row comparisons. The two corrected schedules each admitted eight pairs in all 42 comparisons.

The default `dedicated` edition uses the selected `290f9dad` word library and `ef33255f` issuer. `--edition initial` uses the earlier `64e489ec` library and `6ad9f112` issuer. Both compare against `590a8fd1`, Clang++ and Rust. The `frozen` edition keeps the selected word library and changes only the checked compiler. Pass the prepared pre- and post-unification Core directories when building it.

```sh
./benchmarks/bench study stdlib-word-join-placement --edition frozen \
  --before-core /path/to/pre/core --after-core /path/to/post/core \
  --events build --build /tmp/word-join-frozen
./benchmarks/bench study stdlib-word-join-placement --edition frozen \
  --build /tmp/word-join-frozen --original --cpu 14 --sibling 15 \
  --out /tmp/word-join-frozen-run
```

Choose an available physical CPU and its actual SMT sibling. Prefix the command with `nice -n 19` to match the original launcher’s process priority. The two layouts link the same clock and worker objects, with a 193-byte padding object in one. The original schedule uses a 30 ms child CPU pilot floor and a 175 ms child CPU target. Each admitted pair requires a quiet sibling and at least 98% child CPU/wall time. `--target-ms`, `--blocks` and `--seed` can shorten or repeat the schedule. These settings change the sampling budget. The measured interval remains the allocating join. Each fresh output directory contains `result.json`, `subjects.jsonl` and `groups.jsonl`. The cached build retains each checked unit, marked C source, native object, linked binary, worker address and size.

Use `--events instructions` to count one checked join under the original `join_work` Callgrind marker with eager symbol binding. Each result links its raw profile. Use `callgrind_annotate --tree=both FILE` to inspect worker and callee costs. The `single-word-separator` edition runs a scoped checked source intervention with the post-unification issuer. It substitutes one scalar store for the separator append when the separator has one word, then runs the same digest, timing and instruction observers against stock Vive, C++ and Rust.

```sh
./benchmarks/bench study stdlib-word-join-placement --edition single-word-separator \
  --after-core /path/to/post/core --events instructions --original --case short-rows \
  --out /tmp/word-join-separator-ir
```

### Word and generic clone instructions

The marked selector compares the specialized word join with the generic clone cursor, Clang++ and Rust. It prepares each row and separator before the mark, then counts one allocating join with eager symbol binding. The driver verifies the entire result and disposes of it after the mark. The default uses 32 rows of 32 words with a four-word separator and 128 rows of eight words with a one-word separator.

```sh
./benchmarks/bench study stdlib-word-generic-join-instructions
./benchmarks/bench study stdlib-word-generic-join-instructions --original
./benchmarks/bench study stdlib-word-generic-join-instructions --edition transitions --original
./benchmarks/bench study stdlib-word-generic-join-instructions --edition frozen --original
```

The historical edition rebuilds the pre-bulk and published bulk grids. The transitions edition rebuilds the first bulk append and the fast path for empty rows. Each original grid has seven input distributions and four roles. The frozen edition runs the word and generic procedures from each frozen standard library with its own Core compiler. Pass `--cache DIR` to reuse the issued sources, objects and executables. Use `--artifacts DIR` to retain each profile and its stdout and stderr, or `--case medium-rows` to inspect one distribution. [Instruction results](../../../results/2026-11-02-history/word-generic-join-instructions.md)
