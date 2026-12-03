# Whole compiler exports and checked cursor-copy instructions

From the repository root, run the [replay driver](run.py) with an operation and `--history` to inspect the saved observations. For example, `python3 -I -S -B benchmarks/studies/core/scoped_copy_observers/run.py copies --history` reads the dual-cursor records. Omit `--history` to prepare the pinned sources and collect fresh counts. Choose a compiler export to count its entire process, or `copies` to count marked regions inside the generated worker.

Eight export recipes reissue 124 original whole-process compiler profiles. Each restores the measured compiler and operand graph, runs the actual `nativeC export` or `nativeRust export` under Callgrind, and records its PID, arguments, instruction count and emitted source. The original process counts and complete emitted C or Rust are available for comparison. Whole-process counts include compiler startup, loading, checking and emission. [Source revisions and inputs](sources.json) · [Original process and marker records](original-observations.json.gz) · [Original emitted sources](original-emissions.json.gz)

| Study | Prepared default | Full original process roster |
| --- | --- | --- |
| `core-surface-tag-guard-export-instructions` | Stock and changed inline graphs with one compiler and one input filename | 8 exports of the inline and shared graphs |
| `core-storage-syntax-export-instructions` | Both compilers export the derived key | 4 exports of the derived key and trusted FFmpeg encoder |
| `core-buffer-span-export-instructions` | Both compilers export typed buffer churn | 16 exports of churn, word product, CID framing and RGB rows |
| `core-cid-root-inline-export-instructions` | Both compilers export CID framing | 16 exports of CID framing, cursor copy, RGB rows and word product |
| `core-opcode-bounded-copy-export-instructions` | Both compilers export cursor copy | 16 exports of the same four roots with the later compiler pair |
| `core-wide-field-copy-export-instructions` | Both compilers export APNG copy | 4 exports in held, changed, changed, held order |
| `core-byte-order-rust-export-instructions` | Both Rust emitters export byte comparison | 4 original safe Rust exports |
| `core-projected-cutoff-export-instructions` | Both compiler pairs export their periodic or cutoff boundary | 56 exports across two stages, six production roots and two boundary cases |

Both projected stages use the class-projected compiler at `07ffe474` as their measured baseline. The region and cutoff comparisons use `c2d60e78` and `10378034` as their respective changed compilers. The buffer-span port inputs from `a280dd87` match the complete public `9532f7ae` CID and RGB graphs. [Compiler and operand sources](sources.json)

The `copies` operation reissues the original checked separate-buffer and shared-buffer entries, links the original driver with Clang 18 and GCC 13, and runs complete output checks before profiling. Each profiled client marks disjoint, identical, forward-overlapping, backward-overlapping, short-input and short-output copies at nine lengths. The two short extents return checked frames with exit phases 2 and 3. Each named region contains 256 copies. The default launches six uninstrumented functional checks, then profiles the six distinct clients across 324 named regions. Full launches eight functional checks and profiles the original eight clients across 432 regions. The eight small residual process totals and their 432 named copy counts have separate fields. [Original driver](source/copy_cost.c) · [Checked separate and shared inputs](source/copy-loops.vive)

```sh
python3 -I -S -B benchmarks/studies/core/scoped_copy_observers/run.py root-inline --cache /tmp/scoped-exports --artifacts /tmp/cid-default
python3 -I -S -B benchmarks/studies/core/scoped_copy_observers/run.py projected-cutoff --cache /tmp/scoped-exports --full --artifacts /tmp/projected-full
python3 -I -S -B benchmarks/studies/core/scoped_copy_observers/run.py copies --cache /tmp/scoped-exports --full --artifacts /tmp/copy-full
```

The source build uses a Git checkout containing the public base revisions and Lean 4.19.0. Private historical compiler changes are restored from their measured source deltas. The checked-lanes, DefraDB marker and Regolith issuer modules supply the historical source trees shared with those studies. `--repo` selects the Git source store, `--lake` selects Lake, and repeatable `--compiler ROLE=CORE` options use prepared original SDKs. A warm `--cache` reuses restored inputs, compilers and native clients. Bounded commands run up to four independent processes within the available CPU affinity. Full commands run the recorded roster sequentially by default. `--jobs` selects the parallelism, while the tag-guard command keeps its original single filename and directory across all arms. [Source preparation](products.py) · [Compiler and client receivers](run.py)

`--history` reads the retained original observations for the selected command. On the dual-cursor command, `--retained-c` links the original emitted C and runs the real native clients. The original compiler exports, generated C and Rust, complete child output, and named copy dumps are separate observations.

On the Linux Xeon qualification, all 124 freshly emitted C or Rust outputs matched their original bytes. Each fresh whole-compiler instruction count differed from its corresponding historical count. The reports retain both values for every process. All 432 named native copy regions reproduced the original instruction counts, and the eight residual process counts alternated between 10 and 12. The prepared four-export projected default took under three seconds, and its complete 56-process schedule took 178.250 seconds. [Linux qualification](qualification-linux.json) · [Fresh source and native process observations](fresh-observations-linux.json.gz)

The APNG copy export uses the measured `b19c6285` compiler. The later `360ba423` placement adds proof and benchmark source. Its 169 transitive project modules for `nativeC` are identical, and both independently built Linux compiler executables match byte for byte at 36,057,736 bytes. The `later-source-*` fields retain the separate qualification of that placement.
