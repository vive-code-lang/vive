# Whole compiler exports for scoped sibling reads

Run `./benchmarks/bench study core-sibling-read-export-clock` on Linux with Lean 4.19 and Clang 18. The bounded command runs two alternating blocks for all six original programs. Add `-- --profile original` for the producer's 24 shuffled blocks. Each block measures one complete parent and candidate compiler process per program. The shipping pair runs a separate copy of that schedule. Compiler setup and functional checks finish before timing.

The historical pair compares public parent `9fd6fc95` with `29d597ac`. It verifies ten C and two Rust exports against their complete archived bytes. Each timed compiler writes to the null device, as it did in the original experiment. The paired median uses the elapsed ratio within each block. The compiler footprint uses the complete unstripped executable.

For the shipping pair, the receiver removes the historical `import storage` dialect marker from the shared source graph. Both issuers import the same procedure from that graph. The earlier issuer needs that one marker on its entry wrapper. The receiver compiles all six returned C programs and compares their scalar results, full destination bytes and callback histories to the archived C on the same host. The wide and settled checks include refused projections, bounds and truncated destinations.

The clock source reads the actual disjoint reproduction from `inputs/distinct.vive`. The independent callback fault receiver uses a different program with the same filename. [Historical source and integrated receiver](https://github.com/vive-code-lang/vive/tree/29d597ac6753551a722e8fb6c0cc919fcf5bd4ac/core/examples/sibling-fault-receiver)

## Linux results

Both historical compilers rebuilt byte for byte with the retained Clang 18 recipe. The complete executable grew from 38,955,544 to 39,031,992 bytes, an increase of 76,448 bytes. The fresh runs passed all ten C and two Rust byte comparisons for each historical role. The six compiled programs passed 20 complete host histories per role. The parent refused the sibling read, the candidate admitted it, and both refused the overlapping write.

| Program | Original candidate/parent | Archived ELF replay | Source rebuild | Shipping post/pre, first | Shipping post/pre, second | Shipping guest Ir, post/pre |
|---|---:|---:|---:|---:|---:|---:|
| resource | 1.007× | 1.013× | 1.015× | 1.059× | 1.057× | 1.095× |
| worker | 1.007× | 1.014× | 0.996× | 1.081× | 1.078× | 1.171× |
| chunks | 1.021× | 1.021× | 1.011× | 1.165× | 1.162× | 1.324× |
| wide | 1.016× | 1.025× | 1.018× | 1.319× | 1.323× | 1.508× |
| settled | 1.015× | 1.023× | 1.018× | 1.317× | 1.316× | 1.504× |
| source-control | 1.016× | 1.012× | 1.015× | 1.107× | 1.092× | 1.267× |

Each full cohort contains 288 historical and 288 shipping compiler processes. Each bounded cohort contains 24 per pair. The two fresh profiles of each size total 1,248 observed processes. The separate instruction comparison collected 12 complete compiler profiles.

The wide and settled shipping exports added 44.47 million and 44.25 million guest instructions. Five common allocation and reference-count functions account for 12.30 million and 12.25 million of those differences. Their self counts are separate from the source-reading, admission and lowering work performed by their callers. [Compiler-cost issue](https://github.com/vive-code-lang/vive/issues/89) · [Full comparison](results/xeon-8573c.json) · [Raw process times](results/observations.json.gz)
