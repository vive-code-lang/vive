# Cost of a provable reference disposer

We compare the recorded partial reference disposer at public `c331b777` with two total implementations. `af391c04` attaches a membership proof to each iterated value. The direct implementation uses ordinary folds over the same children. Both prove the same complete memory and conditional exact-once theorems. Two ordinary application exports, the recursive fault client and the file/heap client, emitted byte-identical C to the parent in both studies.

| Shape | Values | First / parent | Direct / parent | Direct paired IQR |
| --- | ---: | ---: | ---: | ---: |
| record | 8 | 1.059 | 1.085 | 1.066–1.100 |
| buffer | 256 | 1.084 | 1.057 | 1.032–1.079 |
| compact | 256 | 1.061 | 1.062 | 1.056–1.075 |
| indexed | 256 | 1.055 | 1.092 | 1.071–1.117 |
| buffer | 4,096 | 1.094 | 1.057 | 1.042–1.079 |

Each row contains 24 balanced process pairs on one Xeon Platinum 8573C core with its physical sibling parked. The timed region releases a preconstructed nested aggregate repeatedly, starting from different initial memories and checking the full-loop digest. The ratio is the median of the paired elapsed ratios. It measures reference execution only. In the direct implementation, the generated C bodies of `release` and its three traversal helpers match the original byte for byte. The actual linked benchmark still took more time in every shape. The measurements do not identify which aspect of the linked binary accounts for the difference.

A fresh run with the published runner repeated the five shapes. Their paired candidate/parent medians were 1.060, 1.074, 1.075, 1.087 and 1.068, respectively. [Replay samples](replay.tsv)

The original `nativeC` executable had 28,606,304 bytes of `.text`. The first proof added 17,504 bytes. The direct implementation added 14,208 bytes. These are compiler sizes. The measured generated workload has its own separate C output.

The [workload](ReleaseBench.lean) links against each already-built checkout’s ordinary compiler modules. Pin the process to a physical CPU, keep its sibling idle, and pass that sibling’s logical CPU number to the runner. `PARENT` and `CANDIDATE` are the two `core/` directories. All process pairs are retained, including rejected offers. [First samples](explicit.tsv) · [Direct samples](direct.tsv)

```sh
python3 run.py PARENT CANDIDATE OUT --sibling SIBLING
```
