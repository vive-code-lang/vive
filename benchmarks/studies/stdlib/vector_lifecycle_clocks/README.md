# Vector disposal, drain and sequence shrink

Seven studies replay the original complete collection lifecycles. The in-child monotonic clock includes filling the collection, performing the selected edit, reading the survivors and disposing of the result. The source records contain 440 input and link-placement combinations, 2,080 pilot children, 4,379 offered groups and 3,200 admitted groups. All 12,292 child results and all 760 printed ratio rows regrade from the original records. [Original measurements](original.json.gz)

| Study | Original source or comparison | Inputs | Admitted groups | Ratio rows |
|---|---|---:|---:|---:|
| `stdlib-vector-suffix-clock` | `8f49b9eae` buffer fill, suffix disposal and refill | 48 | 384 | 48 |
| `stdlib-vector-suffix-fill-clock` | `db9454d21` public vector push, pop and length operations | 48 | 384 | 48 |
| `stdlib-vector-drain-eager-clock` | `19caace83` eager middle-range drain | 64 | 512 | 64 |
| `stdlib-vector-drain-deferred-clock` | Eager versus `a5d600187`, which defers the survivor move until a back yield | 64 | 384 | 192 |
| `stdlib-vector-drain-first-yield-clock` | Eager versus `fc046b0de`, which defers the move until the first public yield | 64 | 384 | 192 |
| `stdlib-vector-drain-additional-ranges-clock` | `bb639c24c` eager versus `dc7cb9a31` first-yield over four additional ranges | 32 | 192 | 96 |
| `stdlib-sequence-shrink-restore-clock` | `f96a3ee3d` word and two-word owning vectors, heaps and wrapped deques | 120 | 960 | 120 |

The original two-role studies pair Vive with Rust 1.88. The three-role drain studies run both checked treatments and Rust in each admitted group. Both original link orders are selectable. The shrink study keeps each role's separately calibrated number of complete calls. The original five research drain revisions and their canonical source revisions have identical complete Git trees.

```sh
./benchmarks/bench study stdlib-vector-drain-first-yield-clock
./benchmarks/bench study stdlib-vector-drain-first-yield-clock --full --comparison historical --audit
./benchmarks/bench study stdlib-vector-drain-first-yield-clock --full --comparison unification
./benchmarks/bench study stdlib-sequence-shrink-restore-clock --ownership-checks
```

The default selects bounded word and owning inputs and runs the original checked and Rust treatments, both frozen Core compilers, and independent Clang++ and Rust controls. The unification comparison holds the historical library, caller and input fixed. It retains the explicit storage import required by the earlier compiler and removes that retired directive for the later compiler. Each full historical group uses the original admitted order and repeat counts. The full schedules require at least 0.98 child CPU time per unit of wall time. The bounded schedules use 0.90. Both require zero busy ticks on the sibling. The runner waits for a quiet sibling before offering a group and reschedules a rejected group at the end. `--raw FILE` writes the actual command, PID, affinity, complete output and admission of each physical child.

`--audit` runs the original allocation hooks separately. `--ownership-checks` runs the source edition's original checker, independent Rust histories, native fault injection, Reference observations and source refusals. The Linux source reissue matched all 36 surviving original checked timer executables byte for byte. The retained-program comparison identifies each original ELF and each rebuilt Rust control individually. The six-container shrink comparison uses the source-rebuilt products. [Xeon qualification](qualification-linux.json) · [Fresh child observations](measurements.json.gz)

On the Xeon Platinum 8573C, the seven source-built historical schedules admitted all 3,200 original groups across 7,476 fresh children. The four-role frozen comparison admitted 880 groups across 3,636 children. Every one of the 40 before/after linked text sections was byte-identical. All 280 published allocation rows matched the fresh hooks, and the seven repeated normal entries took 1.10–1.51 seconds with prepared programs.

The empty 65,536-slot word deque is the clearest remaining language difference. The checked lifetime took 1,259–1,312 ns, Rust took 27–30 ns and the independent Clang++ ring took 9,796–9,980 ns across the two placements. The checked and Rust hook runs each recorded one allocation and one free. The capacity, empty contents and final disposal were observed in all three implementations. The supplied data separate this language comparison from changes between the two frozen compilers. [Paired native measurements](measurements.json.gz)

Preparation requires Linux x86-64, the historical Git revisions, Lean 4.19.0, Clang 18 and Rust 1.88. The source cache defaults to the benchmark checkout's research cache. The CLI accepts `--repo`, `--cache`, `--issuers`, `--cpu` and `--sibling`. An issuer map names the prepared Core directory and its source revision.
