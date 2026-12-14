# The Computer Language Benchmarks Game in Vive

This package builds ten single-threaded Surface programs as separate native executables on Linux and macOS. Start with a five-body simulation or [choose an example](#choose-an-example) by the language feature you want to explore. [Computer Language Benchmarks Game](https://benchmarksgame-team.pages.debian.net/benchmarksgame/)

## Try one

From the repository root, run `./dev build` with Python 3.11+, Clang and the pinned Lean toolchain. Stay in that directory for the commands below. [Compiler setup](../../surface/README.md#start-here)

`--bin n-body` selects the executable. The `1000` after `--` tells it how many steps to simulate. The two output lines give the total energy before and after those steps. [Game sample output](https://benchmarksgame-team.pages.debian.net/benchmarksgame/download/nbody-output.txt)

<!-- vive:run -->
```sh
./vive run examples/benchmarks-game --bin n-body -- 1000
```

```text
-0.169075164
-0.169087605
```

The [manifest](vive.toml) maps `n-body` to [`n_body_main`](main.vive), which parses the step count and opens the output stream. In the [simulation](n-body.vive), `x y z vx vy vz mass:f64` gives all seven fields of a planet the same type. Each decimal coordinate, velocity and mass rounds to binary64 at compile time. `energy(&bodies)` borrows the buffer to read it and `advance(edit bodies,dt)` updates its records in place.

## Pipe FASTA through a second program

Build the generator and the counter in a temporary directory.

```sh
game_dir=$(mktemp -d)
./vive build examples/benchmarks-game --bin fasta -o "$game_dir/fasta"
./vive build examples/benchmarks-game --bin k-nucleotide -o "$game_dir/k-nucleotide"
"$game_dir/fasta" 4 | "$game_dir/k-nucleotide"
```

`fasta 4` writes three records. `k-nucleotide` counts bases in the `THREE` record. Seven of its 20 bases are A, so the first output line is `A 35.000`. After the single-base percentages come percentages for adjacent pairs and counts for five longer sequences. [Stream handling](io.vive) · [FASTA record boundaries](dna.vive) · [Counting](k-nucleotide.vive)

## Choose an example

The study uses the sample and full inputs below. Give numeric sizes after `--` as in the simulation, or pipe the indicated `fasta` output into the program. Redirect `mandelbrot` output to a `.pbm` file to view the image.

| Program | What to look for in the source | Sample | Full | Game rules |
|---|---|---:|---:|---|
| [binary-trees](binary-trees.vive) | Build a recursive variant from fresh child trees, then walk it by reference. | 10 | 21 | [Trees][binarytrees] |
| [fannkuch-redux](fannkuch-redux.vive) | Hold the first entry in a word. Each flip swaps the ends of a prefix and reverses its middle in a scratch buffer. | 7 | 12 | [Permutations][fannkuchredux] |
| [fasta](fasta.vive) | Use a match to build cumulative probabilities and count the thresholds at or below each draw. | 1,000 | 25,000,000 | [Generator][fasta] |
| [k-nucleotide](k-nucleotide.vive) | Pack each `bases[at,k]` slice into a word and merge counts across reading frames in a hash map. | `fasta 1000` | `fasta 25000000` | [Frequencies][knucleotide] |
| [mandelbrot](mandelbrot.vive) | Iterate complex points in binary64 and pack pixels into bytes, one row at a time. | 200 | 16,000 | [Image][mandelbrot] |
| [n-body](n-body.vive) | Load the planets from binary64 constants and update the velocity of each pair. | 1,000 | 50,000,000 | [Orbits][nbody] |
| [pidigits](pidigits.vive) | Compute π using a growing buffer of integer limbs and emit each digit when two estimates agree. | 30 | 10,000 | [Digits][pidigits] |
| [regex-redux](regex-redux.vive) | Count nine patterns and apply five ordered replacements with a [byte matcher](byte-regex.vive). | `fasta 1000` | `fasta 5000000` | [Regexes][regexredux] |
| [reverse-complement](reverse-complement.vive) | Preserve each header, reverse and complement its sequence, then wrap lines at 60 bases. | `fasta 1000` | `fasta 25000000` | [Sequences][revcomp] |
| [spectral-norm](spectral-norm.vive) | Generate row and column products with `static for`. Each step updates the denominator of a matrix entry by integer addition. | 100 | 5,500 | [Norm][spectralnorm] |

In `k-nucleotide`, each call to `map_merge<Sum>` proposes a count of one. The map determines the key and value types. On a hit, `proposal += resident` reads the shared count and updates the proposal in a single lookup.

In `regex-redux`, `static for` generates one call per pattern, in order. In `n-body`, `static for axis in [x y z]` updates each coordinate with its matching velocity. For the first axis, `a.axis += dt*a.v{axis}` becomes `a.x += dt*a.vx`.

In `spectral-norm`, `static expand` puts three `using` bindings in the enclosing scope. Each [`vector_filled(n,1.0)`](../../core/std/owned-vector.md#start-with-a-repeated-value) call allocates and initializes a vector. The vectors stay live through the power method and are released on exit. If an allocation fails, earlier bindings are released automatically.

The input reader and regex matcher import `vector_extend_bytes` from `std.owned_vector`. The declaration `methods vector_extend_bytes as extend_bytes` lets each file append a byte range with `dst.extend_bytes(src)?`.

In [binary-trees](binary-trees.vive), `Branch` receives the two children from left to right. If the second `grow` refuses, the first tree is dropped. If the parent allocation refuses, both children are dropped. `check(grow(depth)?)?` lends a temporary tree to the traversal and frees it afterward.

In `reverse-complement`, `i--` moves back one input byte and `used++` advances the output position. In `fannkuch-redux`, `best .= max(f)` updates the running maximum. It means `best = max(best, f)`.

## Verify and time

```sh
./benchmarks/bench study benchmarks-game
```

The study builds all ten executables in release mode. It compares each small output byte for byte with an offline fixture and prints `probe OK` for each match. A mismatch identifies the first differing byte. [Study runner and fixtures](../../benchmarks/studies/benchmarks_game/run.py)

Pass study options after `--`. For example, `./benchmarks/bench study benchmarks-game -- --bin n-body --full` checks the probe and times 50 million steps.

| Option | What the study does |
|---|---|
| `--bin NAME` | Select one program. |
| `--official` | Also fetch the Game’s sample outputs and compare every byte. The three consumers read the official FASTA sample. |
| `--reference-dir DIR` | Run the same sample checks using local `*-output.txt` files. Include `fasta-output.txt` for any consumer. |
| `--full` | After the small checks, run each selected program once at its full size. Report elapsed process time and output bytes on successful exit. Builds and input preparation happen before timing. |

Run `./dev coverage examples/benchmarks-game n_body_main` to see which properties the checker proves for the simulation. Its report names the providers it relies on for stream operations and decimal conversion. [Reading a coverage report](../../core/design/checked-declarations.md#check-proof-coverage) · [December 2 formal coverage study](../../benchmarks/results/2026-12-02-formal/README.md)

## Compare languages

With `clang++` (C++20) and `rustc` installed, compare Vive against the single-threaded C++ and Rust programs in this repository.

```sh
./benchmarks/bench study benchmarks-game -- --compare --bin k-nucleotide
```

The runner checks each implementation against the small fixture and generates one input with `fasta 2500000`. Each program goes first in one of three rounds. After timing each process, the runner compares its output with the first Vive run. It reports median wall time in seconds and median peak resident memory in MiB. Wall time includes the memory launcher, startup and file I/O. [Comparison runner and default sizes](../../benchmarks/studies/benchmarks_game/compare.py) · [C++ counter](../../benchmarks/studies/benchmarks_game/dna.cpp) · [Rust counter](../../benchmarks/studies/benchmarks_game/dna.rs)

For FASTA, the Vive generator scans all thresholds. The C++ and Rust controls stop at the first larger one. The timings include that difference in the search.

Add `--full` to compare at the full sizes or `--csv FILE` to save each observation. `--previous DIR` adds earlier Vive binaries named after the programs and extends the default rotation to four rounds. Set `--repeat N` to choose the round count. Set `CC`, `CXX` and `RUSTC` to choose the compilers.

For full-size measurements on M5 Max and Xeon, see the 2026 studies. [November 21 storage and inlining study](../../benchmarks/results/2026-11-21-benchmarks-game/README.md) · [November 22 loop optimization study and held-out workloads](../../benchmarks/results/2026-11-22-word-and-record-loops/README.md)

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
