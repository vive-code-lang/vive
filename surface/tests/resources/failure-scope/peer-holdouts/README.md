# Failure-scope holdouts

Six independent histories exercise two ways a consuming provider can return an error outside the Surface domain `Code = 0..4`. They are peer evidence for the synchronous two-owner experiment. The Surface corpus and emitters come from dfebf86f5d324702ca8a5006b6cb354b432c756b; its published observations ran at b298066ed5a0fe0842e4b2b4a34228be1e788b54. The original independent runs used the previously built 6afb634505f00f11ccb663e7d97a69247a6e5b8b Core executables and imports. The Core change between those tool sources and dfeb is the added PLAN.md. [Source and retained receipts](https://github.com/vive-code-lang/vive/tree/dfebf86f5d324702ca8a5006b6cb354b432c756b/surface/tests/resources/failure-scope)

`holdouts.json` specifies both original provider files, the literal edits, six native input lines, four fields of the scripted provider's environment, and expected stdout. The outer variant makes cleanup code 3 return 5 on refusal. Flow 1 carries error 2; flow 3 carries 0. Masks 2 and 3 refuse the outer release after inner success or refusal. The take variant makes the consuming call return 5 on refusal. Flow 0 and masks 1/3 refuse the inner take, and select whether the remaining outer cleanup also refuses. Behavior 0 selects the ordinary native provider in all rows.

Run the six histories under both policies, inline/shared Surface calls and the explicit manual Core controls. The runner calls the checked compiler and links the existing physical Linux host with each compiler. It compares stdout to the literals in the manifest and runs the scripted reference through the same sources. It requires Python, GCC, Clang 18 and the pinned Lean toolchain. With the selected repo on disk:

```sh
python3 replay.py --repo /path/to/vive --bin-dir /path/to/core/.lake/build/bin \
  --lean /path/to/lean --out /tmp/vive-scope-holdouts
```

The output directory must be fresh. `original-stdout.json` holds the 108 observations from the original independent run; the replay writes new command lines, stdout and a separate observed.json. On a trap both public output words remain UINT64_MAX. The real provider frees two allocations, closes three descriptors, and reports the inner release before the outer release. The reference ends with zero held capacity.

## Shared-copy provenance

Provided by Jeff’s Vive Core reviewer for repository qualification. The original packet remains in private local storage. Private board links were removed from this README and the manifest; source pins, exact provider edits, expected stdout and replay source are unchanged. The original 108 observations remain peer evidence until a separately pinned local replay is retained. The script is project contribution under the repository license.

## Local merged-Core replay

At matching `534f9b25` source/tools, all 72 GCC/Clang O2 and 36 scripted Reference observations pass and equal the original 108 full rows. [Local command receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/failure-scope-peer-holdouts.json) retain the actual run; repeated interface replies reference their earlier identical receipt. The native host keeps both output sentinels intact, closes all three real descriptors, and frees both allocations. This is finite additional coverage; no sanitizer, native-fault recovery, general provider equivalence or normal source admission is claimed.
