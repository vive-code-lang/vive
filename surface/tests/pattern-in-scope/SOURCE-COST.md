# Complete source-form screen

Count the frozen whole files, including signatures, domains and helper bodies.
The main candidate removes the artificial helper boundary and uses the same
explicit policy as its match and helper controls. Behavior qualification is a
separate gate; counting source does not establish equivalence.

| Encoding | Pattern Source | Match Source | Helper Source | Pattern + provider | Match + provider | Helper + provider |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cl100k_base | 190 | 212 | 260 | 445 | 467 | 515 |
| o200k_base | 194 | 216 | 266 | 449 | 471 | 521 |

The main pattern removes 22 tokens versus explicit matching and 70–72 versus
helpers: about 10% and 27% of their complete Source respectively. Counting the
common provider reduces the helper comparison to about 14%. Keep and replace
have identical counts; they are policy spellings, not independent tasks.

Each of the seven additive forms removes eleven Source tokens versus its match
control. Their separate counts and exact 34 Source files are in the
[record](results/source-counts.json), alongside the frozen provider and packets.
The base and additive cohorts retain their separate preimplementation revisions.
Both encodings use tiktoken 0.12.0. Joined streams contain the exact Source then
the exact shared provider; counts are not sums of separately tokenized pieces.

This is an informed **Surface-to-Surface** screen. A strongest fair direct-Core
control, host/adapter/observer/transport, SDK, teaching, context, tool replies,
repairs and model usage are outside its accounting. It is neither the minimum
2× Core/whole-agent gate nor a compile-speed, deployment-size or native result.
Preserve the earlier negative complete-task study and qualify the new behavior
before interpreting this as a useful capability gain.

```sh
.venv/bin/python -B surface/tests/pattern-in-scope/source_counts.py \
  --check surface/tests/pattern-in-scope/results/source-counts.json
```
