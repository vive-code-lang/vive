# Exact deque reservation and occupied-run relocation clocks

The first study measures the introduction of exact reservation. The second measures the subsequent change from per-slot relocation to occupied-run movement. Each original clock prepares a fresh ring, times its reserve or end-cycle operation, checks capacity, both canaries and all resident values, then releases the ring. The Rust control uses `VecDeque::try_reserve_exact`. Standard C++ deque does not expose the corresponding backing capacity or exact reserve operation. [Exact-reserve sources and results](../../../../core/bench/deque-exact/README.md) · [Occupied-run sources and results](../../../../core/bench/sparse-run/README.md)

| Study | Selected library | Original issuer | Previous library and operation |
| --- | --- | --- | --- |
| Exact reserve | `2eaa5b63f` | `aaf0e9e22` | `aaf0e9e22` geometric reserve |
| Occupied run | `c058616fe` | `8c1d06105` | `bd4061dc5` exact reserve |

The other checked control calls geometric reserve in the selected library. Each 84-row clock crosses words and two-word owners, seven operations, two real link placements and three pairwise controls. The scored programs use 65,536 residents. A 64-call pilot calibrates the fastest whole child in each pair to 175 ms. Eight alternating paired blocks must produce the expected complete digest, use at least 98% child CPU per wall time and see zero busy sibling ticks. The stored PID journal projects the actual child rows. [Original clock program](../map_mutation/source/fresh-elapsed.py) · [Source issuance and link placement](products.py)

```sh
./benchmarks/bench study stdlib-deque-exact-reserve-clock
./benchmarks/bench study stdlib-deque-occupied-run-reserve-clock
./benchmarks/bench study stdlib-deque-exact-reserve-clock -- --regrade
./benchmarks/bench study stdlib-deque-occupied-run-reserve-clock -- --full --cohorts historical
./benchmarks/bench study stdlib-deque-occupied-run-reserve-clock -- --full --cohorts shipping --seed 92819
```

The normal selection times a wrapped 4,096-word ring and an owning quarter-tail ring at the same size, with two paired blocks per comparison and a 25-ms calibration target. Each selector checked 14 complete one-call frames, 20 pilot children, 20 accepted pairs and three normal plus ten allocation-denial owner histories per checked issuer. Warm preparation plus execution took 2.606 s and 2.559 s on the Xeon. A source-only cold run needs Linux x86-64, Clang 18, Rust 1.88 and Lean 4.19. A prepared `--cache` or a `--products` directory containing `exact`, `sparse`, `before` and `after` reuses the actual programs. Use `--check --full` for all original one-call outcomes and owner histories, and `--prepare` to issue and link the actors.

All 168 published scalar rows regrade from the 3,524 original children. They admitted 1,344 of 1,594 attempted pairs. Running the retained executables again produced 3,024 children and 1,344 of 1,344 admitted pairs. The separate source rebuild produced 3,046 children and 1,344 of 1,355 admitted pairs. All 32 rebuilt timed entries match the originals in bytes, size and address. The linked executables differ. [Original children and groups](history.json.gz) · [Fresh observations](measurements-linux.json.gz) · [Artifact and admission results](qualification-linux.json)

In the matched occupied-run rebuild, growing a wrapped full ring by one slot took 0.137–0.138× the previous exact policy for words and 0.699–0.703× for owners. Both shipping issuers use the same current library and the same 28 geometries. Four separately executed cohorts, covering two seeds per selector, each admitted 448 pairs across 56 checked/previous-issuer or checked/Rust comparisons. No geometry crossed 5% in the same before/after direction in all four cohorts.

Against Rust, 24 of the 28 shipping geometries were at least 5% slower in every cohort. Adding one slot to a contiguous full word ring took 12.90–14.45× Rust, while the wrapped word case took 1.32–1.41×. The owning equivalents took 1.08–1.10× and 1.09–1.10×. Alternating 32,769 front removals and back insertions took 3.16–3.35× Rust for words and 2.75–2.78× for owners. The occupied-run issue tracks dense backing storage. The queue investigation tracks the end-cycle work. [Dense checked deque storage #170](https://github.com/vive-code-lang/vive/issues/170) · [Queue and vector costs #105](https://github.com/vive-code-lang/vive/issues/105) · [Separate whole-call and region instruction counts](../ring_reserve_counts/README.md)
