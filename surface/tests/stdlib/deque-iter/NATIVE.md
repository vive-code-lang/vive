# Native replay of borrowed deque iteration

Run the [typed client](application.vive) from the repository root.

```sh
(cd core && lake build vive nativeC)
python3 surface/tests/stdlib/deque-iter/check.py --output /tmp/deque-iterator --cc gcc
```

Use a fresh output directory. The [runner](check.py) checks six
[independent histories](CASES.json) and one denied resize. Each runs on
Reference and on native C at `-O0`, `-O2` and with AddressSanitizer
and UndefinedBehaviorSanitizer. It checks the returned words and the order
and size of each allocation and release.

## Draft qualification

The [runner](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-iter/check.py) replays all six [frozen cases](CASES.json) without
changing the [Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-iter/application.vive) or its
[Reference receipt](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-iter/QUALIFIED.md). It also replays the previously reported
growth-refusal probe in both call modes by denying attempt 1 with the frozen
early-close inputs. Its independent expectation is `Unexpected`, words
`[2,0,0,0]`, two attempts and zero elements held on return.

The [vector observer](../vector-views/observer.c) provides the allocation
callbacks. The runner adapts only its input and entry call for five words.
Successful resize always moves the block. A refused resize keeps the old block
live. Four slots require 36 bytes (four words and four occupancy bytes), and
eight require 72. Allocation attempt numbers start at zero.

| Histories | Requested bytes | Released blocks in order |
| --- | --- | --- |
| Full pass, alternating ends, wrapped window, exhaustion and reuse | `[36]` | Attempt 0 at cleanup |
| Early close, then successful push | `[36,72]` | Attempt 0 during resize, then attempt 1 at cleanup |
| Refused initialization | `[36]` | None |
| Early close, then refused growth | `[36,72]` | Attempt 0 at cleanup |

Every native run matched the independent result words and complete allocator
trace. There were zero live blocks at exit and no calls to free a null pointer.

## Reproduce

From the repository root with Lean 4.19.0 and Clang 18 available, use a fresh
output path inside the task scratch directory.

```sh
lake -d core build surfaceCompiler declarations vive nativeC
python3 -B surface/tests/stdlib/deque-iter/check.py \
  --cc clang-18 --output "$VIVE_TASK_DIR/deque-iter"
```

Executed on 2026-11-23 (Toronto) with compiler, provider, facade and runtime
source at `f642ddc821fc72909171e8c992ee91d95718345b`, frozen packet at
`ba93a172c`, Lake `5.0.0-6caaee8` / Lean `4.19.0`, and Clang `18.1.8`.

| Stage | Actual exit and scope |
| --- | --- |
| Lake and replay | 0 each. All 25 recorded replay child processes exited 0. |
| Surface and Core | 0 for the provider and Source checks, both exports with populated source maps, and Core admission of both emitted graphs. |
| Core Reference | 0 in both call modes. 14 matching observations, with zero elements held and no faults. |
| Native C | 0 for all six builds and executions. 42 matching observations across `-O0`, `-O2` and `-O1` with ASan+UBSan and leak detection. Both sanitizer stderr files were empty. |
| Surface components | 2,533 passed with zero skips, exit 0, through `scripts/surface_tests.py surface/tests/component` after building `packageCore`. The first run exited 1 because that binary was missing. |

This covers the bounded word ring and the copied-word client observations. The
empty ring, invalid range bounds and other element types stay outside this
replay. Native evidence here uses the checked optimizer and C runtime on Linux.
The raw capture is pending authenticated private Release publication. This
runner regenerates it from the recorded checkout.
