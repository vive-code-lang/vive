# Disjoint sibling fault receiver on RC1

The frozen owned-element sibling client checks and runs on `f5551dfd306629c3c6decf6c91daa1833be03f9c`. The true-overlap control still rejects. All six selected native executions pass under GCC13.3 fatal AddressSanitizer/UndefinedBehaviorSanitizer: three sibling modes and three distinct-backing controls. There were no source edits, compiler rebuilds, old-issuer replays, installations, sampling runs or broad suites.

## Selected source and tools

The client sources and `audit.c` in this directory are unchanged copies of the previously frozen scratch files. The baseline packet remains unchanged. The RC1 issuer is `/tmp/vive-core-sibling-loans-01a16eb3/source/core`; its Git HEAD independently reports the full pin above. Core supplied the issuer attribution; this receiver did not reconstruct the compiler build. Both installed tools came from `.lake/build/bin`, the runtime from this issuer's `runtime`, and checking/export explicitly used `VIVE_STDLIB` pointing to this issuer's `std`.

`siblings.vive` and `distinct.vive` each report `checked 11 typed procedures`; both native exports succeed. `overlap.vive` borrows its source from the same right child it edits. Both checking and native export refuse at line6 with:

```
'vive_exclusive_0_root' has a live read span or reference
```

The original baseline cannot distinguish sibling disjointness from this overlap: both reject there. RC1 changes that admission outcome while retaining the actual overlap rejection.

## Actual native observations

| Mode | Callback action | Native result | Trace bytes0–3 |
| --- | --- | --- | --- |
|0|Edit then succeed|true; answer911|171,9,1,201|
|1|Edit then ordinarily refuse|false; sentinel1234567 unchanged|171,9,2,202|
|2|Edit then modeled fault|false; sentinel1234567 unchanged|171,0,0,0|

These exact outcomes occur in both admitted clients. Byte0 is written after the owned resident is edited. Byte1 is written by a source procedure that reads the left view. Byte2 records the wrapper's ordinary result, and byte3 records the outer caller's ordinary continuation before cleanup. The exported boolean alone does not distinguish refusal from fault; the source mode, markers and actual release trace do.

Every sibling execution releases its five allocations exactly once; every distinct-backing control releases its six allocations exactly once. Raw ordered releases and the final result records are in `evidence/siblings.native.stdout` and `evidence/distinct.native.stdout`. Both native stderr files in the portable packet are empty.

In sibling fault mode the actual release identities are `4,5,3,2,1`: edited right payload, remaining right payload, left payloads, then shared backing. Every release callback sees `171,0,0,0`. Thus host release callbacks do run during unwind. The source observer and ordinary caller continuation do not run. No source observation of the view occurs after its backing is released in these selected executions.

The same-issuer distinct control retains its baseline observations, including the fault release order `5,6,1,4,3,2` and identical markers. This is a causal control on the new issuer, not an old-baseline rerun.

## Semantic and validation limits

The unchanged selected reference fault branch (`Vive/Values/Reference/Machine.lean:50`) releases current and saved frames, then stops rather than resuming an ordinary caller edge. `Reference/Primitive.lean:148` defines recursive structural release and host-release observations; borrowed references and slices do not own their contents. `Disposal.lean:92` includes retained caller values at reachable fault sites in disposal requirements. A Git diff in the selected issuer reports no changes to these three files between baseline8cb65a78 and RC1f5551dfd.

These are synchronous `split.call`/`edit.call` cases with `buffer<owner>`. They do not qualify concurrent fork scheduling, asynchronous cancellation, arbitrary foreign traps, custom trusted host adapters or general compiler/native refinement. Exact finite admission and physical release behavior are established for these receivers only. The baseline's separate stored-view and mandatory-resource restrictions remain baseline observations, not newly rerun RC1 cases.

## Reproduction

Keep the supplied source files together. With `VIVE_RC1_ISSUER` selecting the frozen issuer directory and `VIVE_RC1_OUT` selecting an empty generated-output directory, check and export using that issuer's tools and `VIVE_STDLIB=$VIVE_RC1_ISSUER/std`. Export `run` as `vive_receiver`. Compile `audit.c` with `-DGENERATED` set to the chosen generated C file, `-I $VIVE_RC1_ISSUER/runtime`, and the recorded GCC sanitizer flags. The executable runs all three modes. `evidence/commands.json` preserves the actual complete argv, working directory, exits and raw output filenames for this campaign in the original scratch location. No harness or source mutation is required.
