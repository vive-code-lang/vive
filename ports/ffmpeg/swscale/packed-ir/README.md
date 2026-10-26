# Ordinary packed map loops

The experiment replaces each of the published converter's 11 forward,
two-view `map` bodies with an ordinary procedure that uses one checked
`bytes.read` and `bytes.write` per element. Input divisibility, destination
capacity, pointwise mapper calls, byte order and first failure remain explicit
in Vive. Both versions use source at `a52772e66aeabd72a857d3fbbba4bd98c6363a1e`
and compiler `fc5d5d5307b5efda65744ae73528238c06740a34`. This experiment
does not change the shipped map frontend. [Source recipe](compare.py)

The in-process comparison used preallocated frames on one shared Apple M5
Max, one thread per arm, and the same FFmpeg 8.1.1 oracle for all three arms.
Each of the 51 direction/size combinations ran all six arm orders twice.
The 1-minute machine load moved from 7.72 to 11.41. Every stock, published
and candidate frame matched the independent stock CLI before and after the
1,836 measurements. [Raw observations](timing.tsv) · [All medians and quartiles](timing.json)

| 1920×1080 direction | Candidate / published, median [IQR] | Candidate / stock |
| --- | ---: | ---: |
| Gray → RGBA | 0.081 [0.077, 0.083] | 0.509 |
| RGB24 → RGBA | 0.494 [0.459, 0.504] | 2.185 |
| RGBA → RGBA | 0.236 [0.221, 0.261] | 6.028 |
| RGBA → RGB24 | 0.920 [0.862, 1.007] | 4.208 |

At Apple Clang 21 `-O3`, the full image export changed from 914 to 648
generated C instruction labels and 61,261 to 57,162 bytes of C. Clang
reported zero vectorized loops on the published source and two on the
candidate. The ARM64 object grew from 7,632 to 8,080 bytes. These are
whole-export results. Code layout and inlining can affect directions whose
pixel loop source was unchanged.

Run `python3 ports/ffmpeg/swscale/packed-ir/compare.py --report timing.json --tsv timing.tsv`.
The runner reads the immutable published source with `git show`. The compiler
and stock build can be supplied with `--native-c` and `--stock-build`.

A separate adapter expanded the full public map conformance fixtures,
including reverse traversal, in-place updates and captured words. It compared
all 648 two-view and 72 captured in-place cases with the Lean interpreter and
native output, including refusals, faults, prefix preservation, narrowing and
both native and portable byte order. The reverse native fixture also checked
window aliasing and owner release. The reference reads the ordinary
procedure's input type because these trial procedures have no map metadata.
[Effect replay](qualify.py) · [Reference checker](Reference.lean)

```sh
python3 ports/ffmpeg/swscale/packed-ir/qualify.py --compiler-core "$CORE" --lake-bin "$LEAN/bin"
```
