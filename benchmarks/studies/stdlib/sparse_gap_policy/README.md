# Sparse-gap movement, capacity checks and complete lifecycles

A sparse slot array owns values at selected logical positions. These studies open a gap at a specified cut, then consume the entire resulting array in order. Each successful caller returns a digest of every position and both words of each live owner. The capacity study has its own caller, which makes 65,536 guarded queries with either zero or 256 growth requests.

The three elapsed selections preserve the compact-mask, cold-split and occupancy-dispatch sources. The dispatch clock was measured separately. The two historical accounts of the cold-split clock refer to the same physical children. The actual checked bodies, Clang++ programs, Rust program, clock driver and independent arithmetic models are under [source](source) and in [products.py](products.py).

| Source role | Git revision | Change to the original checked operation |
| --- | --- | --- |
| Released body | `5fd5cdf0740c75116b1abf00622003c6a4297c81` | Reserve and move each occupied value from the end |
| Compact | `7157bf950721922069de8063da21acd30aa4aa90` | Walk the occupied bits of each backward window |
| Split | `7f035eaa5b02350ea49fa6057d4e03c5021d5096` | Keep the capacity-preserving path small and move the growth work to a helper |
| Dispatch | `b80b154606d1d13ace27ef23960056d38a865019` | Select dense, sparse or mixed windows from their occupancy |

## Run the studies

```sh
./benchmarks/bench study stdlib-sparse-gap-compact-clock
./benchmarks/bench study stdlib-sparse-gap-split-clock
./benchmarks/bench study stdlib-sparse-gap-dispatch-clock
./benchmarks/bench study stdlib-sparse-gap-capacity-marks
./benchmarks/bench study stdlib-sparse-gap-registered-marks
```

Each command accepts `-- --products DIR` for a prepared `historical/before/after` tree. A cold run takes Lean 4.19, Clang/Clang++ 18 and Rust 1.88 on Linux x86-64. `--historical-core`, `--before-core` and `--after-core` select matching checked issuers. The normal clocks use three original 16,384-slot inputs, short calibrated blocks and complete output checks. The normal counter commands retain three original capacity inputs or a small set of whole calls. Warm outer times on the Xeon were 0.62–1.09 seconds.

`--full` runs all 16 elapsed inputs in both original link orders or every marked counter for the selected study. A historical elapsed cell has six three-arm permutations. The shipping cohorts have four rotations of the two checked issuers, Rust and Clang++. `--cohorts released` measures the actual public library body. `--cohorts intervention --focus sparse-narrow/owners --full` puts that body and one changed source into the same post-unification SDK and compares both to Rust and sized Clang++. Each process returns its own wall and thread CPU clocks. A scored group requires zero busy sibling ticks, at least 98% thread CPU/wall for every child and an independently checked complete digest.

The capacity and registered counters require Callgrind. `--full --held DIR` additionally profiles the actual original program set. `--full --check` runs the 110 valid frames and one invalid cut across 159 source/role/layout programs. The fifteen ownership frames retain allocation attempts, transfers, releases, resident contents and refused operations. Passing `--sanitizer-cc` at preparation enables the same histories under ASan/UBSan. Removing the partial-window mask changes exactly three of the six original boundary outcomes. The two original rejected source programs retain their diagnostics under the historical public preview and both shipping issuers. `--regrade` rechecks the retained observations without executing a product.

## Measured results

* All 48 original elapsed cells regrade from 1,035 physical children, including 144 pilots and 288 admitted three-arm groups out of 297 attempts. The held executables repeated the 288 groups in 289 attempts. Reissuing the source repeated them in 291 attempts. The original, held and rebuilt tapes are separately identified in [the measurements](measurements-linux.json.gz).
* The historical issuer reproduced all 25 original C units. Its public preview independently reproduced the same units. All 20 whole-call kernel object text sections and all 20 complete historical checked elapsed executables matched the recorded products byte for byte. The original capacity driver's C source was absent. Its restored caller preserves the argv, digest, stdout/stderr clock channels and marked procedure. Its machine code differs from the held caller. All ten capacity counts matched for held, historical, pre- and post-unification programs.
* Each of the 250 original whole-call guest counts matched both its held and reissued executable. There are 242 recorded original per-child output journals and eight additional sized-Clang++ counters backed by the original 110-frame grade. The live full panel includes 999 profiles. The 220 checked pre- and post-unification whole-call profiles matched, and all 40 paired checked elapsed executables were byte-identical. The original reference, sanitizer and resource campaign is retained separately from the 450 newly checked ordinary and sanitizer ledger frames.
* Opening a one-slot gap at the front of 16,384 slots holding 256 two-word owners took the released checked library **3.68–3.91× Rust** and **2.30–2.53× sized Clang++** across both seeds and link orders. Among the eight payload/shape combinations, this was the one that exceeded both baselines by 5% in both placements and seeds. Swapping only the post-unification checked policy reduced elapsed time by 2.5–6.2%. The original thin Clang++ owner occupies eight bytes. The matched shipping controls use a 16-byte extent-bearing Clang++ owner and a 16-byte Rust boxed slice. Vive stores an additional occupancy byte.
* The same sparse-owner call used 576,915 guest instructions in the released library, 419,710 with compact, 420,788 with split and 422,839 with dispatch. Rust used 537,916 and sized Clang++ used 960,621. These whole-call counts cover preparation, gap opening, drain and disposal. The elapsed and instruction results do not assign the remaining cost to any individual phase.

The full per-cell paired ratios, source/image correspondence, input and ownership denominators, and archived capacity values are in [the Xeon qualification](qualification-linux.json). The original per-process fields and schedules are in [the historical record](history.json.gz).
