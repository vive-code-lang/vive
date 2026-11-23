# The Computer Language Benchmarks Game in Vive

These ten single-threaded [Surface](../../surface/README.md) programs implement the [Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/) tasks. Each source file is an example you can read on its own. They share a [package](vive.toml) and build as individual native executables on macOS and Linux. The algorithms use Vive and its standard library, including the arithmetic for π and the regex matcher.

## Try one

From the repository root, follow the [build instructions](../../core/README.md#try-it) if this is your first build. Select a program with `--bin` and pass its argument after `--`.

```sh
./vive run examples/benchmarks-game --bin pidigits -- 23
./vive run examples/benchmarks-game --bin mandelbrot -- 200 > /tmp/set.pbm
```

The first program prints two rows of ten digits and a final row beginning with `626`. The second writes a black-and-white image. To pipe two programs together, build them first.

```sh
./vive build examples/benchmarks-game --bin fasta -o /tmp/fasta
./vive build examples/benchmarks-game --bin k-nucleotide -o /tmp/k-nucleotide
/tmp/fasta 1000 | /tmp/k-nucleotide
```

## Choose an example

For the three programs that read standard input, the size is the argument to `fasta`. All other programs take the size directly. The links in the last column give the Game’s rules and sample outputs.

| Vive source | What to look for | Sample | Full | Rules |
|---|---|---:|---:|---|
| [binary-trees](binary-trees.vive) | Allocate a recursive variant with boxed children, walk it by reference and drop the whole tree. | 10 | 21 | [Trees][binarytrees] |
| [fannkuch-redux](fannkuch-redux.vive) | Rotate permutations, borrow a slice and reverse prefixes in a scratch buffer. | 7 | 12 | [Permutations][fannkuchredux] |
| [fasta](fasta.vive) | Generate every random base from the seed and search the cumulative probabilities. | 1,000 | 25,000,000 | [Generator][fasta] |
| [k-nucleotide](k-nucleotide.vive) | Pack bases into word keys and merge counts in a growing standard-library hash map for every reading frame. | stdin 1,000 | stdin 25,000,000 | [Frequencies][knucleotide] |
| [mandelbrot](mandelbrot.vive) | Iterate complex points in binary64 and pack pixels into a binary PBM, one row at a time. | 200 | 16,000 | [Image][mandelbrot] |
| [n-body](n-body.vive) | Update five orbiting bodies in a buffer of records and report energy before and after the simulation. | 1,000 | 50,000,000 | [Orbits][nbody] |
| [pidigits](pidigits.vive) | Grow a buffer of integer limbs and emit a digit when both estimates from Gibbons’ spigot agree. | 30 | 10,000 | [Digits][pidigits] |
| [regex-redux](regex-redux.vive) | Compile nine patterns, count each separately and apply five ordered replacements. | stdin 1,000 | stdin 5,000,000 | [Regexes][regexredux] |
| [reverse-complement](reverse-complement.vive) | Preserve each FASTA header and reverse, complement and rewrap the sequence. | stdin 1,000 | stdin 25,000,000 | [Sequences][revcomp] |
| [spectral-norm](spectral-norm.vive) | Generate two matrix-vector products with `static for` and run the power method with three vectors. | 100 | 5,500 | [Norm][spectralnorm] |

[main.vive](main.vive) defines the entry points. [io.vive](io.vive) handles streams, grows the input buffer as bytes arrive and formats numbers. [dna.vive](dna.vive) walks FASTA records by line. The [byte regex matcher](byte-regex.vive) implements the subset used here. It fits the positions of each pattern in one word.

The DNA alphabets, probabilities, planets and output formats come from the Game. The planet constants use exact binary64 bits. The package grants access to the standard library’s OS operations and floating-point rounding and conversion for decimal output.

## Verify and time

```sh
./benchmarks/bench study benchmarks-game
./benchmarks/bench study benchmarks-game -- --official
./benchmarks/bench study benchmarks-game -- --bin n-body --full
```

The [study runner](../../benchmarks/studies/benchmarks_game/run.py) builds in release mode and checks small examples offline. `--official` also downloads the Game’s sample outputs and compares every byte, including the PBM. The FASTA sample supplies standard input to the three consumers. Use `--reference-dir DIR` to read local copies of the original `*-output.txt` files instead.

`--full` adds one run at each selected large size. It records elapsed process time and the byte count written to a temporary file. Compilation and preparation of input files are outside the clock. The small outputs are checked for correctness. The large runs check process completion and report single observations. Omit `--bin` for all ten.

## Compare languages

See the [M5 Max and Xeon results](../../benchmarks/results/2026-11-22-word-and-record-loops/README.md) for all ten programs, [independent workloads](../../benchmarks/studies/benchmarks_game/holdout.py) and experiments that isolate remaining costs. The [earlier comparison](../../benchmarks/results/2026-11-21-benchmarks-game/README.md) covers owned storage and cross-module calls.

```sh
./benchmarks/bench study benchmarks-game -- --compare --bin k-nucleotide
./benchmarks/bench study benchmarks-game -- --compare --full --official --csv /tmp/game.csv
```

The [Clang C++](../../benchmarks/studies/benchmarks_game/control.cpp) and [Rust](../../benchmarks/studies/benchmarks_game/control.rs) controls use the same single-threaded algorithms. They use standard-library collections and implement the same spigot and byte-regex subset. See the [C++](../../benchmarks/studies/benchmarks_game/dna.cpp) and [Rust](../../benchmarks/studies/benchmarks_game/dna.rs) DNA code for the library choices. All three builds use ordinary release optimization without LTO, fast math, extra libraries or CPU-specific intrinsics.

Run `--compare` at the [iteration sizes](../../benchmarks/studies/benchmarks_game/compare.py) or add `--full` for the last column of sizes above. Each round rotates the order of the implementations. Every process reads the same input and writes to a file. The runner compares the complete outputs outside the clock, reports median wall time and peak resident memory, and can save each observation to CSV. The wall clock includes the small memory-measurement launcher, program startup and I/O. It excludes builds and input preparation.

Add `--previous DIR` to include an earlier set of Vive executables named after the programs. The default round count puts each implementation first once. Set `--repeat N` to change it. Set `CC`, `CXX` or `RUSTC` to choose a compiler. These comparisons measure the implementations in this repository. The Game’s published rankings include programs that use different algorithms, libraries and parallelism.

[binarytrees]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/binarytrees.html
[fannkuchredux]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/fannkuchredux.html
[fasta]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/fasta.html
[knucleotide]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/knucleotide.html
[mandelbrot]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/mandelbrot.html
[nbody]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/nbody.html
[pidigits]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/pidigits.html
[regexredux]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/regexredux.html
[revcomp]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/revcomp.html
[spectralnorm]: https://benchmarksgame-team.pages.debian.net/benchmarksgame/description/spectralnorm.html
