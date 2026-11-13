# Overlapping backpointer copies in Surface

The [Source implementation](source.vive) repeats the preceding bytes into the
caller’s mutable buffer. With distance two, count six and history `[1,2]`,
the six output bytes become `[1,2,1,2,1,2]`. The loop reads the live buffer
so it observes bytes that it wrote on earlier iterations.

The public function handles a zero distance immediately. Otherwise it passes
the half-open window `input[0..back+count]` to the private worker. Checked
arithmetic and the mutable window ensure the whole range fits before the first
write. The worker uses ordinary direct byte loads and stores on one root.
The program needs no provider, explicit rollback or FFmpeg-specific compiler
rule. It retains the upstream LGPL-2.1-or-later notice.

## What passed

The contract and manual expectations were [frozen before execution](CONTRACT.md).
The existing optimized Core port ran first. It and both normal Surface call
modes passed the same twelve literal and boundary histories through Core
Reference and Apple Clang 21 native code at O0 and O3 on M5 Max.

The [native receiver](check.c) replayed the original port’s valid and invalid
matrix separately for each of those six native libraries.

| Existing input class, per native library | Cases | Expected behavior |
|---|---:|---|
| Valid distance, count and padding | 25,740 | The actual stock FFmpeg `av_memcpy_backptr` and checked implementation produced the same complete buffer. The result matched the count, or zero for distance zero. |
| Declared buffer one byte too short | 25,155 | Checked refusal preserved every byte and the distinct output sentinel. |
| Maximum-word distance or count | 2 | Checked refusal preserved the two-byte input and its surrounding canaries. |

Stock used the original `libavutil/mem.c` from FFmpeg n8.1.1 Git revision
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The stock routine was called
only with valid pointers and ranges. In the checked runs, the C prototype
included the mutable pointer, length, distance, count and output pointer.
Both Source API replies matched the frozen schema. All comparisons passed
on the first target run. The compile and runtime performance of this client
and its use inside a codec were outside this qualification.

Supply a linkable stock n8.1.1 libavutil with its dependencies and the pinned
Core Lake. The original recorded Darwin run linked a dynamic library built
from the stock archive.

```sh
for arm in core inline shared; do
  python3 surface/tests/algorithms/backpointer/runtime.py "$arm" /tmp/vive-backpointer \
    --lake "$LAKE" --stock "$LIBAVUTIL"
done
```

The [Darwin evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/backpointer-darwin-20261113.tar.gz)
keeps the scripts, stock build commands, exact Source/Core programs and public
observations. Inspect the saved grid results and complete literal outputs with

```sh
python3 scripts/artifacts.py restore backpointer-darwin --from release
root=.research-cache/evidence/pattern-in-scope/backpointer-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```

[Separate execution and compiler measurements](../../../../benchmarks/results/2026-11-13-surface-backpointer/README.md)
compare the seven original FFmpeg copy shapes and isolate the checked loop form
that prevents bulk ordered copying.
