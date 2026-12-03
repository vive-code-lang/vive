# Native runtime of the MJPEG IDCT

On Apple M5 Max, the two rank-three schedules reduced runtime for a full 8-bit AC block by 26% across two seeds. The horizontal stage specializes on 8-bit precision. A 12-bit block uses its original horizontal loop and the scheduled vertical loop, reducing runtime by 8%. Both stages preserve the order of the eight multiply-accumulates for each output. [Core workload](../../../core/tests/integration/loop_affine/rank.vive) · [FFmpeg port](https://github.com/vive-code-lang/vive/blob/44509ba670315564c451203f617d49bd8a1bae0c/ports/ffmpeg/mjpeg/idct.vive) · [Paired samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/idct-m5.json.gz)

| One block | Seed 20261102, ordinary → scheduled | Seed 7112026, ordinary → scheduled |
| --- | --- | --- |
| Full AC, 8-bit | 214.4 → 157.9 ns<br>−26.0% [−26.7%, −25.6%] | 208.7 → 154.1 ns<br>−26.3% [−26.4%, −26.2%] |
| Full AC, 12-bit | 214.5 → 196.9 ns<br>−8.3% [−8.8%, −7.6%] | 226.0 → 203.6 ns<br>−8.2% [−9.2%, −7.2%] |
| DC only, 8-bit | 56.6 → 55.9 ns<br>−0.9% [−1.3%, −0.5%] | 55.0 → 58.0 ns<br>+5.4% [+5.1%, +5.7%] |
| Short workspace, 8-bit | 46.1 → 46.2 ns<br>+0.0% [−0.3%, +0.9%] | 46.5 → 47.2 ns<br>+0.8% [+0.4%, +1.4%] |

The clock covers one callable export. It allocates an owner, loads the input, runs the IDCT, publishes the workspace and drops the owner. The ordinary arm disables the two rank-three entry guards in a copy of the same generated C. Both arms retain the original scalar fallback, the DC path and the wrapper's load/store plans. Apple Clang 21.0.0 compiled both at `-O2` and linked them into one process. The compiler was captured at 08:15 UTC on November 3 from a working tree based on `f21eb9387caf09f196c59c3742ca8b9751ca49e3`. The final compiler at `44509ba67` emitted identical C workers, guards and loop bodies. The complete generated files differed on one line because the timing driver requested the public name `vive_rank_kernel` and the qualification driver requested `vive_rank_idct`. This comparison isolates the schedule choice within Vive. Handwritten C++/Rust throughput and whole-decoder latency were unmeasured here.

Each seed generated four 128-word blocks with coefficients in [−2000, 2000]. The short case passed 70 words. Both native arms matched the scalar T.81 oracle on the status and all 1,024 destination bytes of all 32 seed/shape/input combinations. The 80 retained pairs each timed 1,024 calls per arm, with alternating order. The table gives per-arm medians, the median paired change and its two-sided 95% sign-test interval. DC and short-workspace calls run the scalar path and showed no consistent 5% change across seeds. [Oracle and execution coverage](../../../core/tests/integration/loop_affine/rank.py) · [Shared interval calculation](../../measure.py)

## Replay

At compiler revision `44509ba67`, the independent oracle, checked reference and generated C agreed on all 149 rank, triangle, dependence and IDCT outcomes. Clang source coverage recorded horizontal/vertical point visits of 512/512 for full 8-bit AC, 0/512 for full 12-bit AC and 0/0 for both the DC and short controls. The synthetic reduction visited 512 points. The strict and inclusive triangles visited 28 and 36 points respectively. [Final compiler coverage and cohort replay](idct-coverage.json)

```sh
python3 core/tests/integration/loop_affine/rank.py --coverage /tmp/vive-idct-coverage
```

The raw measurement stores the timing driver and the exact edit that disables the two schedule guards. Extract them in a temporary directory and rebuild against the desired Core compiler and runtime.

```sh
work=$(mktemp -d)
python3 - "$work" <<'PY'
import gzip, json, sys
from pathlib import Path
raw = Path('benchmarks/results/2026-11-03-unified-loops/idct-m5.json.gz')
files = json.loads(gzip.decompress(raw.read_bytes()))['replay_files']
for name in ('bench.c', 'prepare.py'):
    (Path(sys.argv[1]) / name).write_text(files[name])
PY
python3 "$work/prepare.py" core/.lake/build/bin/nativeC \
  core/tests/integration/loop_affine/rank.vive core/runtime clang
"$work/bench" 20261102 > "$work/seed-20261102.tsv"
"$work/bench" 7112026 > "$work/seed-7112026.tsv"
```
