# Resident slice predicate and address clocks

The predicate clock measures a complete traversal of a prepared slice. The address clock measures the effect of moving the same checked machine function within a cache line. Each has its own input sizes, paired orders and denominator.

```sh
./benchmarks/bench study stdlib-slice-split-predicate-clock
./benchmarks/bench study stdlib-slice-split-address-clock
./benchmarks/bench study stdlib-slice-split-predicate-clock -- --edition after --all --cpu 80 --sibling 81
./benchmarks/bench study stdlib-slice-split-address-clock -- --schedule original --cpu 80 --output /tmp/split-placement.json
```

Use an available physical core and its actual sibling. The Linux builds use Lean 4.19, Clang 18, x86-64-v3 and Rust 1.88.0. `--cache` selects a reusable product directory and `--core` accepts an already built matching Core issuer. `prepare.py predicate --sources-only` stages the public workload without compiling it. The default times four predicate cells or two address cells with two alternating arm orders and a 5 ms target per arm. `--all` runs every original cell at that bounded duration. `--check-only` checks complete output words on empty, short and measured inputs. `--output` retains the fresh child records.

## Stateful predicate traversal

The original clients compare checked Vive with Rust 1.88 slice iterators. They construct a slice of words or owning two-word payloads once before the clock. Each traversal folds every returned chunk length into the output word and includes the complete predicate-call count. Rust compares the referenced resident with the first resident and, in the periodic modes, also accepts every eighth predicate call. The eight modes cover `splitn(0)`, `splitn(1)`, forward first-resident equality, forward periodic, reverse periodic, alternating reverse iteration, `splitn(4)` and `rsplitn(4)`. The first two perform zero predicate calls. The clock excludes input allocation and disposal. A separate allocator observer checks for zero allocation, resizing and release inside each timed traversal.

The two sizes are 4,096 and 65,536 elements. Each input runs in clock-first and kernel-first link orders. All nine retained workload and support files from timed source `663374d94` match public `eebada354`. The historical reissue uses the public `cea48e724` compiler and runtime. `--edition before` and `--edition after` use their frozen `b5df8260c` and `c6014b6e7` source and compiler. Their private worker passes the read-only mode by value, so both use the published scalar C fixture from `5b33a3790`. The Rust control and public state-query entry are the same across editions.

The original 64 cells contain 512 admitted pairs out of 721 attempts. Each arm calibrated to 175 ms, with eight balanced pair orders per cell, at least 98% child CPU/wall and zero sibling busy ticks. At 65,536 words the historical forward first-resident Vive/Rust ratios were 9.911 and 5.006 in the two link orders. Alternating reverse traversal of owners measured 0.716 and 0.705. The stock forward implementation is sensitive to link layout. The existing issues distinguish the equality specialization from generic cursor and callback costs. [Known predicate specialization](https://github.com/vive-code-lang/vive/issues/93) · [Cursor traversal cost](https://github.com/vive-code-lang/vive/issues/144)

## Same machine function at four addresses

The second experiment uses the held-key word implementation from `equal.vive`. One fixture contains a single matching separator at the first position. The other repeats the matching value every four words. The linker places the same 193-byte `state_query` at address offsets 32 and 48 modulo 64 for the unique fixture, and 0 and 16 for the repeated fixture. It preserves each input and link order within its pair. Preparation checks the literal machine bytes and each actual linked address. The report names the two addresses directly. Both executables run checked Vive.

The original eight cells admitted 64 of 76 attempted pairs under the same 175 ms protocol. At 4,096 words the original repeated 0/16 ratios were 1.282 and 1.311. The unique 32/48 ratios were 0.562 and 0.554. `--all --instructions --check-only` reissues the 16 Callgrind marks around one complete `state_query` and compares each count with its original count. The elapsed differences have the same guest instruction count within each matched pair.

Both studies retain every original pilot, offered group, acceptance decision, PID, output, CPU/wall fraction, sibling count and elapsed interval. Only the executable prefix in the recorded argument vector is shortened to its basename. `--archived-only` regrades these records with the published original checker. `--schedule original --cpu N` runs the original calibrated scheduler on freshly built programs. With `--output`, the sibling `.children` directory retains its raw records. These clocks use complete resident queries. The catalog’s small native split cases measure their own fixed shapes, and the held-key Clang++ range comparisons have separate programs.

The original independent ownership observer compares the sequence of predicate addresses, original chunk ranges and values, allocation refusals, live resident payloads and cleanup with Rust. It also checks selected outcomes through Core reference execution. Run `python3 benchmarks/studies/stdlib/slice_predicate/witness.py` for the bounded corpus or add `--all` for the full original histories.

## Linux qualification

On a Xeon Platinum 8573C, the fresh historical runs admitted 512 of 535 predicate pairs and all 64 address pairs. Each rebuilt predicate program matched the literal bytes and linked addresses of its original timed functions. The complete ELF files differed. All three issued C units matched their original files. The full Rust observer checked 10,048 histories, and both checked programs ran 10,079 trials including 26 allocation refusals.

At 65,536 words the fresh calibrated forward first-resident Vive/Rust ratios were 9.974 and 5.030. Two bounded runs of the post-unification compiler measured 9.982 and 10.000 in clock-first order, then 6.062 and 5.009 in kernel-first order. The frozen pre/post programs have identical timed symbol bytes and addresses on all eight predicate executables. At 4,096 words, one complete forward query used 69,713 guest instructions in Vive and 24,636 in Rust. In the separate address experiment, all 16 one-query instruction counts matched the originals at both offsets. Warm public defaults took 0.34 seconds for predicates and 0.21 seconds for addresses. [Full paired rows, custody checks and build costs](qualification-linux.json)
