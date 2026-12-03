# Updates inside typed records

Does updating a counter copy its whole record? Each sample selects one
of four histograms and one of 48 bins. The [Vive source](tally.vive)
increments that bin and the channel total. The table stays in L1. An
unnecessary record copy moves 392 bytes per edit.

The [one-sample and batch cases](case.toml) time a native call, including
the entry checks. One sample repeats the same bin. A batch visits each
bin once in a fixed permutation. The driver checks every bin and total,
including the prefix retained when an invalid bin interrupts a batch.

```sh
./benchmarks/bench check 'core-typed-histogram-*'
./benchmarks/bench run 'core-typed-histogram-*'
```

Compare time per sample. If the gap persists in batches, check for
whole-row transfers inside the loop. If it shrinks, inspect the caller
and the entry checks before changing the loop.
