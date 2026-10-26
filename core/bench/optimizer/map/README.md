# Reserved map cost

On one Xeon Platinum 8573C core, Vive took **1.38×** as long as Rust running the same eight-lane map algorithm and **1.75×** as long as Rust’s standard `HashMap`. The Rust implementation of the eight-lane map itself took **1.26×** as long as `HashMap` (paired interquartile range 1.25–1.29×). The first comparison still includes differences in source implementation, compiler, calling convention and optimizer. [Timings and compiler flags](reserved-map-linux.json) · [Raw paired samples](reserved-map-linux.tsv)

| Implementation | Median per lifecycle | Vive time / implementation, paired median [IQR] |
| --- | ---: | ---: |
| Vive `std/hash_map.vive` | 3.137 ms | 1.000 |
| Rust, same table layout and algorithm | 2.298 ms | 1.383 [1.354, 1.391] |
| Rust `std::collections::HashMap` | 1.805 ms | 1.747 [1.723, 1.767] |

Each call reserved capacity for 65,536 keys, inserted them, looked up and updated them in a deterministic permutation, erased them in insertion order, and destroyed the table. All three returned `2101378120463482880`. Each of 24 trials ran four calls per implementation, with all six method orders represented equally. The timer includes allocation, zeroing where required and release. It excludes process startup and result verification. The standard control uses the same integer hash and operation order. [Vive workload](../../collections/map.vive) · [Rust standard control](../../collections/containers.rs)

The matched Rust control uses the same zeroed Vive allocation, eight-lane fingerprint scan, full encoded-key comparison, linear group probing, displacement counters, payload layout and checked slice accesses. Growth is unreachable after reserving. On 32 and 65,536 keys, both implementations matched the digest oracle, all 144 and 294,912 released words respectively, and the untouched output on allocation refusal. Four untimed traces checked 178 operations, including wrapped probes, displaced erasure and a fingerprint subtraction that sets a neighboring candidate bit. [Matched map](map.rs) · [Validation runner](check.py)

## Where time remains

Callgrind 3.22 counted 31.26 million guest instructions and 7.29 million data writes for Vive, 21.08 million and 1.77 million for matched Rust, and 16.29 million and 1.44 million for standard Rust. Simulated L1 data misses were within 0.5% across the three. The Vive lookup helper `map_seek` accounts for approximately 62% of its instructions. Its 4.47 million writes target the shared word frame or machine stack. These counts cover one full lifecycle under simulation. [Callgrind counters](profile.tsv)

Two separate experiments modified only the emitted C of `03cc107`, whose reserved-map translation unit is byte-identical to `0d2ad30`. Forcing `map_seek` inline took 0.954× the original time [0.915, 0.991] but grew application instructions from 2,424 to 3,159 bytes. Keeping one shared lookup body and passing its scalar inputs by value took 1.013× [0.979, 1.053]. The raw samples retain the other arms in their original run order. [Inlining change](probes/inline.diff) · [Shared lookup change](probes/shared.diff) · [42 timing trials](probes/seek-ablations.tsv)

The strongest diagnostic reused the checked value slot returned by a successful lookup for the immediately following update to the same key. This removed one repeated search and took 0.841× the original time [0.825, 0.873]. The change applies to this one call sequence. Changing the key, erasing the entry, or writing its control word makes the cached slot stale even when both calls return success. A general compiler pass would need to prove that the key and owner contents and extent survive the interval, that nested calls perform the same deterministic reads, and that every live output and failure effect is preserved. [Emitted-C experiment](probes/reuse.diff) · [24 timing trials](probes/reuse.tsv)

## Reproduce

Run from `core/` on Linux with the pinned Lean toolchain, Clang and Rust installed. Set `CPU` to an available logical CPU with an idle SMT sibling. The recorded execution used CPU 68 and Vive revision `0d2ad30f25cfeab86e6c0b53ee1fb58cf7c03f8e`.

```sh
lake build nativeC
python3 bench/optimizer/map/check.py --compiler .lake/build/bin/nativeC \
  --runtime runtime --out /tmp/vive-map-check
python3 bench/optimizer/map/run.py --compiler .lake/build/bin/nativeC \
  --revision "$(git rev-parse HEAD)" --runtime runtime --cpu "$CPU" --cycles 4 \
  --out /tmp/vive-map --records /tmp/vive-map/records
```

To reproduce guest instruction and data-access counts, run the same command for `rust/map_reserved/run` and `rust-matched/run` with separate `--callgrind-out-file` paths.

```sh
taskset -c "$CPU" valgrind --tool=callgrind --collect-atstart=no \
  --toggle-collect=collection --dump-instr=yes --collect-jumps=yes \
  --branch-sim=yes --cache-sim=yes --callgrind-out-file=/tmp/vive-map/vive.cg \
  /tmp/vive-map/vive/map_reserved/run 65536 1 0
```

To build one of the emitted-C experiments against the recorded compiler, set `EXP` to `inline`, `shared` or `reuse`. The driver prints the success flag, digest and nanoseconds for four complete calls.

```sh
base=/tmp/vive-map/vive
variant=/tmp/vive-map/probe-$EXP
mkdir -p "$variant"
patch -s -o "$variant/collection.c" "$base/map_reserved/collection.c" \
  bench/optimizer/map/probes/"$EXP".diff
clang -O3 -march=x86-64-v3 -ffunction-sections -std=c11 -I runtime -I "$variant" \
  -DVIVE_COLLECTION -DENTRY=procedure_0 -DSLOTS=23 -DDIGEST=18 \
  -c bench/optimizer/workloads/collection-adapter.c -o "$variant/adapter.o"
ld -r --gc-sections -u collection "$variant/adapter.o" -o "$variant/app.o"
clang -Wl,--gc-sections "$base/clock.o" "$variant/app.o" "$base/runtime.o" \
  -pthread -ldl -lm -o "$variant/run"
taskset -c "$CPU" "$variant/run" 65536 4 0
```
