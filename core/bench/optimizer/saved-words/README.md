# Forwarding a saved word

When a save leads directly to a restore on the same row, the native compiler assigns the original value to the destination and takes the restore's success edge. Other predecessors still execute the restore. The [Lean proof](../../../Vive/Model/Optimization/SavedWords.lean) compares both raw Core dispatches with the replacement, including all row fields and shared state.

On [the checked call loop](../scalars/call-loop.vive), 1,024 calls produced the same digest and complete row observations with **zero** native `malloc`/`free` pairs, down from 1,024. In [the two-path fixture](other-entry.vive), the adjacent path went from two pairs to one and preserved the older saved word. The other path still used one pair and recovered the original word after its source register changed. Run `python3 bench/optimizer/saved-words/check.py` from `core/`.

We separately timed [a checked export](digest.vive) whose count and words come from the host at runtime. Each call allocates and copies the full input slice, folds the requested words, releases its private buffer, and returns a status and result. At 4,096 words, median whole-call time fell from **41.665 to 5.372 µs**. A zero-count control copied the same buffer and took **1.159 and 1.156 µs**. [Driver and independent result checks](driver.c) · [All 120 pairs](timings.tsv)

| Input payload / requested count | Outcome | Before, µs | After, µs | Paired after/before, median [IQR] |
| --- | --- | ---: | ---: | ---: |
| 256 / 256 | Digest | 2.640 | 0.323 | 0.1232 [0.1170–0.1245] |
| 4,096 / 4,096 | Digest | 41.665 | 5.372 | 0.1271 [0.1207–0.1294] |
| 131,072 / 131,072 | Digest | 1,652.467 | 385.102 | 0.2326 [0.2267–0.2398] |
| 4,096 / 4,097 | Bounds failure, output unchanged | 42.033 | 5.382 | 0.1272 [0.1247–0.1288] |
| 4,096 / 0 | Empty digest | 1.159 | 1.156 | 0.9959 [0.9852–1.0284] |

The baseline was the ordinary compiler at `7cc9b0e`. The measured candidate corresponds to `0d2ad30f25cfeab86e6c0b53ee1fb58cf7c03f8e`, including its scratch analysis and scalar placement. In the emitted export the change eliminates the push/pop, its cleanup, and the need for explicit private scalar locals. The table measures these changes together. The workload uses the Core copied-word ABI and includes no database operations.

The [runner](bench.py) used Clang 18.1.3 with `-O3 -march=x86-64-v3` on Linux x86-64, Xeon Platinum 8573C, CPU 68 with its sibling idle. Across 24 paired blocks it alternated compiler order, shuffled cases, and supplied the same runtime-generated payload to each pair. The driver verified every returned status and digest after timing, including the untouched output on failure, then verified that the input had not changed. Input generation, validation and process startup were outside the timer.

```sh
python3 bench/optimizer/saved-words/bench.py --before /path/to/before --after /path/to/after --cpu 68 --out /tmp/saved-words.tsv
```

Each snapshot directory supplies its own `nativeC` executable and matching `runtime/`.
