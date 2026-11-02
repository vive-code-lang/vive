# Packed, ranked and one-walk ordered splits and initial child reversal

Four original native schedules measure one prepared operation in each of two executable placements. The split clock opens one map or set at a borrowed pivot. The reversal clock reverses one or both exclusive child slices of an initialized vector. Construction, complete ordered readback and final owner settlement occur outside both clocks.

| Study | Original source and comparison | Comparison cells | Admitted pairs | Child processes |
| --- | --- | ---: | ---: | ---: |
| `stdlib-ordered-split-packed-clock` | Packed `367978209`, Rust and Clang++ | 56 | 448 | 1,158 |
| `stdlib-ordered-split-rank-clock` | Ranked `d081923bf`, packed `9ce86ef2a`, Rust and Clang++ | 84 | 672 | 1,740 |
| `stdlib-ordered-split-one-walk-clock` | One walk `bc0495007`, ranked `d081923bf`, Rust and Clang++ | 84 | 672 | 1,722 |
| `stdlib-child-reversal-original-clock` | Eight-word `58edececa`, single-pair `56c037ad8`, Rust and Clang++ | 60 | 480 | 1,424 |

Each partition source has seven map and seven set inputs. They cover empty, small-middle, exterior, one-lower, half-mixed and large quarter partitions. The ten reversal inputs cover empty, sixteen items, one child of 4,096, both children of 16,384 and a complete 65,536-item reversal for words and owners. The original independent owning controls carry a single pointer. Later equal-width descriptors have a separate clock.

Prepare these programs with the source builder described in the [ordered interval guide](README.md). Its four family arguments are `partition-packed-original`, `partition-rank-original`, `partition-linear-original` and `reverse-words-original`. The ordinary study runs a small-middle partition or one 4,096-word child, in both placements. Use `--all --original-order` for the original eight-block orders and calls per child. The separate `--comparison unification` selects the same checked source with the before and after compilers and the independent Rust and Clang++ implementations. The original packed comparison supplies Rust and Clang++. Its compiler comparison takes the checked-pair batch size from the Rust pair for the same input and placement.

On the Xeon Platinum 8573C, all 30 historical checked, Rust and Clang++ programs reproduced their entire original executable text section. The complete ELF files differ. All 284 original input, placement and comparison cells passed with 2,272 admitted source-issued pairs from 2,355 offers. Each prepared default took 0.28–0.32 seconds. The four original-order replays took about four to six minutes each. The two compiler-comparison seeds use the same prepared source, a shorter batch and eight pairs in each cell.

The [qualification](early-qualification-linux.json) identifies the selected inputs, physical program comparisons, observed durations and group counts for each run. The [native samples](early-measurements-linux.json.gz) record each child’s return value, repeat count, operation duration and scheduler observations. The [historical child identities](early-child-identities.json.gz) retain the original worker PIDs and process start times.
