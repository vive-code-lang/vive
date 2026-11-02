# Xatu typed-rank selection clock

This study times one rank selection over prepared owning records. The original checked library allows two partition credits per resident before switching to deterministic pivots. The selected library allows four. Both use the same checked compiler. The independent Rust 1.88 subject calls `select_nth_unstable` on records containing an owning `Box<[u64; 2]>`.

The original C driver starts and stops monotonic wall and thread CPU clocks around the selection. It checks every returned resident identity and the final digest after each operation. Rust also checks the original payload pointer and both stored words. Each invocation prepares and destroys its residents outside the timed region. The seven fixtures hold 4,096 or 65,536 residents, including a 2,048-record child selection. They retain all 21 observed role-specific identity frames. [Original C driver](source/clock-typed-rank.c) · [Original Rust subject](source/clock-typed-rank.rs)

## Run

```sh
./benchmarks/bench study stdlib-xatu-typed-rank-clock --history
./benchmarks/bench study stdlib-xatu-typed-rank-clock --stage-only --cache /tmp/typed-rank
./benchmarks/bench study stdlib-xatu-typed-rank-clock --cache /tmp/typed-rank
./benchmarks/bench study stdlib-xatu-typed-rank-clock --cache /tmp/typed-rank --all-cells
./benchmarks/bench study stdlib-xatu-typed-rank-clock --cache /tmp/typed-rank --full
```

Source preparation reads public Git revision `dadec057bc690a2a152d69b01daa72d1bb78e051` and applies the retained file deltas. The normal library and compiler use `8b00df7c`. The selected library uses its child `61601671`. The checked compiler reads the original marked client, which adds the historical identity readback to `owners.vive`. Rust's source-path remap restores the original filename embedded in the linked program. [Source inventory](source/revisions.json.gz) · [Selection policy change](source/four-credit.patch)

The physical clock runs on Linux x86-64-v3 with a physical core and an idle SMT sibling. Use Lean 4.19.0, Clang 18.1.3 and Rust 1.88.0 to reproduce the qualified products. The runner accepts `--lake`, `--cc` and `--rustc` paths. Use `--cpu N --sibling M` to select a particular pair, `--out DIR` for a new raw observation directory, or `--products DIR` to exercise six supplied executables.

Every physical run first checks 84 one- and three-call children across all seven inputs, roles and ELF placements. The default then clocks three cells spanning both comparators, both link orders and the cropped child. It calibrates to 8 ms for the faster timed region and runs two opposite-order blocks. `--all-cells` applies this bounded schedule to all 16 cells. `--full` restores the original eight-call pilots, 160 ms target, eight shuffled blocks per cell and seed 296431. Each accepted pair requires at least 0.98 whole-child and timed-region CPU/wall for both children and zero busy sibling ticks. [Original clock and admission operator](source/elapsed.py)

## Observations

The historical replay reconstructed all 16 published rows from 32 pilots and 482 pair attempts. It reproduced the exact child order and all 128 accepted blocks. Across the eight layout/fixture cells per comparator, selected/normal median time ranged from 0.737× to 1.154× and selected/Rust ranged from 0.843× to 8.305×. [Original physical observations](source/history.json.gz)

The fresh Xeon Platinum 8573C build reproduced both emitted C units, the two checked objects, three C drivers, the complete Rust static archive and all six linked executables byte-for-byte. Public source staging matched 288 original compiler, runtime, library and client inputs plus all ten selected-library inputs. The selected tree also contains the compiler’s original structural-keys input. The source-built and supplied default runs each admitted six pairs. The source-built 16-cell run admitted all 32 bounded pairs with an idle sibling. The original full schedule ran on CPUs 58/59, and the fresh bounded schedules ran on 92/93. [Qualification and paired rows](qualification.json) · [Fresh child records](samples.json.gz)
