# Range proof selection

The Values compiler proves which word and byte indexes are in bounds. It now finds indexed loads and stores in the existing instruction array. A procedure with no such access returns an empty plan without copying its instructions. For each candidate relation, the compiler records which instructions could use its certificate.

Two tests avoid unnecessary forward dataflow solves. An unguarded rule starts with no length fact. Only a read of the matching storage length into the proposed limit can establish that fact. A guarded rule needs an indexed access on a backedge that the unguarded plan has yet to prove. The solver and certificate checks still decide which bounds checks the emitter may remove. [Selection](../../../../Vive/Values/RangeBounds.lean) · [Transfer functions and soundness](../../../../Vive/Values/RangeFacts.lean)

## Measurements

The comparison uses the released byte-loop compiler at `c2220fc` and the indexed selection change in this directory's revision. All 400 successful requests produced byte-identical output, and all 1,080 rejections matched in status, stdout and stderr. Eight separately observed native exports reached the solver half as often. The DefraDB comparator went from four solves to two. A generated program with 32 reachable workers went from 64 to 32. These debugger runs were outside the timers. [Solve counts](solves.tsv)

| Timed operation | Released | Indexed | Paired indexed/released |
| --- | ---: | ---: | ---: |
| Range pass on the DefraDB byte comparator, 1,024 iterations | 45.52 ms | 23.29 ms | 0.509 |
| Range pass on MD5 zero fill, 3,072 iterations | 23.69 ms | 11.83 ms | 0.497 |
| Range pass on PNG CRC, 1,536 iterations | 33.53 ms | 16.08 ms | 0.479 |
| Range pass on the PNG table procedure with no indexed access, 8,192 iterations | 1.62 ms | 1.08 ms | 0.665 |
| Complete compilation of the 32-worker program | 11.34 ms | 11.01 ms | 0.974 |
| Complete compilation of `search_run` | 6.75 ms | 6.82 ms | 1.014 |

Each table time is an arm median. The ratio is the median of paired ratios. All eight pass interquartile ranges fell below one. The geometric mean of the 22 full-compiler median ratios was 0.9988. Four full-compiler interquartile ranges fell below one, 17 included one and one fell above. The generated 32-worker case had the largest full-compiler gain. The complete compiler was 6,904 bytes larger. [All paired cells](cells.tsv)

The full-compiler timer covers process launch through exit and discards emitted C after verifying output in a separate untimed corpus comparison. The pass timer starts after parsing and type checking. It repeatedly selects a plan for the checked procedures, consumes the number of certificates, and checks equal counts between arms. That timer used the same native driver object for both arms and replaced only the range-selection object when linking the released arm. [Pass driver](Pass.lean) · [Scaling fixture generator](generate.py)

Each full-compiler cell has 24 pairs and each pass cell has 16. Case order is shuffled within a trial with seed 173733. The released arm runs first on even trials, the indexed arm first on odd trials. A separate warmup pair for each cell was excluded. All 1,372 children exited successfully. Each child's initial observed CPU mask was 68. The SMT sibling was reserved. A stored DefraDB query campaign ran on other cores of the same host. Interquartile ranges describe the observations.

An earlier version still copied the instructions of ineligible procedures. It cut the active pass times, but slowed the no-access PNG control by 9.8%. Its separate 22-case full-compiler geometric mean was 1.0082. The indexed version above replaced it.

The release was also built on `6b0bdf0`, with its newer cursor and FFmpeg work. Against that parent, all 1,968 requests matched exactly, including 551 successes and 1,417 rejections. This build completed 340 targets and the audit checked 5,465 public theorem declarations. The Core machine matched 2,778 byte-loop observations and both Clang and GCC matched 5,556 protected-page calls apiece.

## Reproduce

Use Lean 4.19.0 and build each compiler with `lake build nativeC` in its own Core checkout. Generate the scaling programs with `python3 bench/optimizer/value-ranges/planning/generate.py /tmp/vive-scans`. The existing paired compiler driver takes the two `nativeC` paths and accepts extra exports. Include MD5 init/final, DefraDB byte comparison, byte-loop fill, PNG header and the three generated scans. [Compiler driver](../measure_compile.py)

To build the pass driver, copy `Pass.lean` to `RangePassMain.lean` in each temporary Core checkout. Add a `[[lean_exe]]` named `rangePass` with root `RangePassMain` to its `lakefile.toml` and run `lake build rangePass`. For example, `.lake/build/bin/rangePass std/md5.vive md5_zero 3072` prints elapsed nanoseconds, accumulated certificate score, rounds and selected procedure count.
