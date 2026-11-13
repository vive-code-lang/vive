# Direct comparison edges in two Surface clients

[Surface statement comparisons](https://github.com/vive-code-lang/vive/commit/8a5a4a51a)
restore Core’s unit-stride trip for the FFmpeg backpointer loop. The generated
Core shrank from 160 to 138 lines. Core identifies the advancing source read;
the destination still uses `back+i`, and the plan has no bulk-copy candidate.
It selects grouped lanes. Their run-time guard requires the complete source
and destination ranges to be disjoint. Long repeating copies operate on
overlapping ranges and reach the scalar fallback that Clang can vectorize.

## Native execution

M5 Max, Apple Clang 21 O3. Each of twelve blocks interleaved the old and new
generated Core in both call modes and the ordinary Core byte loop. All 420
samples passed the original consumed-output oracle. Times are median ns/call;
the ratios are medians of within-block pairs.

| Period | Copied bytes | Prior inline | Direct inline | Direct/prior | Prior shared | Direct shared | Direct/prior | Core byte loop |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 128 | 120.07 | 119.87 | 0.992 | 119.77 | 120.03 | 1.004 | 14.37 |
| 17 | 4,096 | 988.46 | 991.46 | 1.007 | 990.54 | 993.65 | 1.003 | 45.53 |
| 64 | 4,096 | 101.44 | 120.18 | 1.188 | 101.32 | 120.12 | 1.182 | 40.71 |

At period 64, disabling Core loop lowering still produced 119.57 ns for the
new graph versus 101.20 ns for the prior one in a second four-arm comparison.
Apple Clang emitted 64-byte vector bodies for both fallback loops. The prior
body can finish its vector path with zero remaining bytes; the new fallback
retains at least one. At count 4,096 it leaves 64 bytes for scalar cleanup.
At count 4,097 it leaves one. The old graph also has an eight-byte cleanup
loop. These observations come from the retained arm64 objects and disassembly.

An independent length sweep tested 21 combinations in both forward and reversed
object-link order, with eight counterordered blocks each. At period 64 and
count 4,096, new/prior with normal lowering was 1.168 and 1.173 in the two layouts.
At 4,097 it was 0.989 and 0.979. At 4,160 it was 1.172 and 1.212, then 1.002
and 0.994 at 4,161. The same transition persisted with Core loop lowering
disabled. Other periods and shorter counts had different results, including
wins. More useful loop facts alone do not predict the resulting native clock.
[Open compiler work](https://github.com/vive-code-lang/vive/issues/386)

## Compile time

Median wall milliseconds across eight interleaved, fresh command invocations
with warm inputs. Each untimed comparison checked the emitted Core and C bytes.
The clocks apply to a single backpointer export.

| Call mode | Surface to Core, old → new | Core to C, old → new | Clang O3 object, old → new |
|---|---:|---:|---:|
| Inline | 191.05 → 198.47 | 26.10 → 26.21 | 41.23 → 47.50 |
| Shared | 193.96 → 192.52 | 25.58 → 25.64 | 40.45 → 47.54 |

The exported inline worker’s Mach-O text grew from 296 to 408 bytes. With Core
loop lowering disabled it measured 296 and 280 bytes respectively.

## Application behavior

Both normal Surface call modes passed twelve manual backpointer histories in
Reference and Clang O0/O3. All four native builds matched 25,740 stock FFmpeg
calls and 25,157 refusing cases apiece. Six additional genuine narrowing cases
preserved their partial writes under both modes. The DefraDB reader and checked
window retained identical closed APIs, all 27 frozen Reference and full native
observations per mode, and both actual Rust storage routes passed 24 tests
apiece. The reader’s inline Core shrank from 269 to 203 lines, and the window
from 314 to 248. Our first Rust replay picked Lean’s bundled Clang and failed
on a missing C standard header. Selecting Apple Clang restored the host build.

The [226-file replay packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/direct-conditions-clients-20261113.tar.gz)
records compiler revision `dad98eb22`, old graph controls, successful and failed
commands, generated C, assembly, all timed samples, grids, and actual Rust logs.

```sh
python3 scripts/artifacts.py restore direct-conditions-clients --from release
packet=.research-cache/evidence/pattern-in-scope/direct-conditions-clients-20261113
python3 -O "$packet/saved.py" "$packet"
```
