# Compiling cascading restores

A restore's success arm can contain the only save to the next bank. With N banks in a chain, removing one impossible success edge at a time can require N passes over the same procedure. The entry analysis propagates a bit for each potentially nonempty bank along reachable edges. In this benchmark all masks remain zero, so one checked flow solution identifies all the impossible successes.

| Banks | Original (ms) | Repeated pruning (ms) | Entry analysis (ms) |
| ---: | ---: | ---: | ---: |
| 8 | 7.60 | 7.80 | 7.75 |
| 32 | 8.43 | 9.49 | 8.97 |
| 64 | 9.74 | 13.91 | 10.65 |
| 128 | 12.57 | 28.65 | 14.73 |
| 256 | 20.09 | 81.58 | 25.61 |

The original compiler is `7eaff403`. Repeated pruning is `6360df0`. Both later compilers emitted byte-identical C at all five sizes. Median peak RSS at 256 banks was 16.5 MiB for both. On existing programs, repeated pruning and entry analysis took 8.09/8.33 ms for the pointer walk, 8.61/8.89 for the recursive tree, 8.15/8.28 for the prefix export and 10.25/10.82 for the vector. [Timing rows](timings.tsv)

These are fresh `nativeC` processes parsing, checking and emitting C to the null device on an Intel Xeon Platinum 8573C. Each of 15 rounds swept the widths in ascending order. At each width we shuffled the three compilers with a fixed seed (2905). Cascade invocations used logical CPU 88. The four ordinary programs ran on CPU 90. The tables report median wall time. The raw samples record wall, user and system time in seconds, and peak RSS in KiB. [All 405 invocations](samples.csv)

The pass only rewrites a single host entry that starts with empty saved stacks. Calls, tail calls, forks, row moves, unsupported library operations, and incomplete flow solutions use the existing whole-program analysis. The checked native fixtures exercise loops, multiple pushes to one bank, failed restores, conditional saves, allocation failure, cleanup, and calls that return with saved words. [Regression runner](check.py)

Use the existing scaling runner with two compiler snapshots to regenerate the cascade inputs and compare them on one allowed CPU. It also runs the ordinary programs. [Scaling runner](../scaling/late-reach.py)

```sh
python3 bench/optimizer/scaling/late-reach.py \
  --before /path/to/before/nativeC --before-label 6360df0 \
  --after /path/to/after/nativeC --after-label entry-flow \
  --cpu 0 --broad-pairs 16 --ordinary-pairs 16 --out scratch-reach-results
```
