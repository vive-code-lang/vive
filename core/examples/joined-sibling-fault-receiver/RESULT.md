# Joined workers with a retained sibling view

The independent extension of original receiver `fb1772` checks and executes on installed issuer `58ab612edab4dd565dcfb68b76440b0e1a567689`. Four actual native cases pass under GCC13.3 fatal AddressSanitizer and UndefinedBehaviorSanitizer: normal callback success, callback ordinary refusal, callback modeled fault, and one physical pthread-launch denial. The negative client attempting to transfer the held view into a worker rejects.

The original frozen files and packets remain unchanged. All new work is in this scratch directory. No compiler rebuild, shared checkout change, broad suite, timing or old-issuer replay occurred.

## Probe and actual admission

`joined.vive` retains both owned sibling ranges and a shared left view in the parent while two independent word workers run. The left worker computes7+1; the right computes11+2. Following a successful join, the source records their sum and actually reads the held left view before invoking the original, unchanged callback. The old after-callback and outer-caller markers retain their original meaning.

`vive check joined.vive` reports `checked 14 typed procedures`, and native export succeeds. `transfer-view.vive` instead supplies `src:slice<owner>` to an actual worker that reads its length. Both checker and native export reject at line37:

```
parallel slot 'src' of type 'slice<owner>' is not mobile
```

This separates holding a view in the parent from transferring it into a joined worker.

## Actual result and release tape

The marker columns below are, in order: callback-after-edit; original after-callback read; original wrapper status; outer ordinary continuation; successful worker-result sum; authored launch-refusal marker; restored input-word sum on launch refusal; actual post-join view read.

| Case | Exported result | Eight markers | pthread attempts/real/joins/denied |
| --- | --- | --- | --- |
|Callback success|true;911|171,9,1,201,21,0,0,9|1/1/1/0|
|Callback ordinary refusal|false;sentinel1234567 unchanged|171,9,2,202,21,0,0,9|1/1/1/0|
|Callback modeled fault|false;sentinel1234567 unchanged|171,0,0,0,21,0,0,9|1/1/1/0|
|Physical start denial; callback mode0|false;sentinel1234567 unchanged|0,9,3,202,0,222,18,0|1/0/0/1|

Every case releases all five owned allocations exactly once. The raw tape includes every release identity, payload, byte size and marker snapshot:

- Success release identities:4,5,3,2,1.
- Callback ordinary refusal:5,4,3,2,1; the first right payload has been edited from3 to9.
- Callback modeled fault:4,5,3,2,1. Host release callbacks run during unwind. The post-join read already recorded9, while the original after-callback/caller markers remain zero.
- Physical launch denial:5,4,3,2,1; right payloads remain4 and3 because the callback did not execute. The authored `unstarted` continuation reads the still-live parent view (9), observes the restored worker inputs (7+11=18), then takes the ordinary caller refusal/cleanup path.

`outputs/joined.native.stdout` is the actual complete tape. Native stderr is empty and the process exits0. The exported false boolean by itself does not distinguish the three refusal/fault cases; the selected source paths, markers and actual start/join observations do.

## Why one denial point is sufficient

The selected source/spec emits exactly one pthread_create per joined dispatch: the left worker uses the new pthread, the right worker runs in the caller, and pthread_join precedes continuation selection. This receiver interposes that actual pthread_create call and returns EAGAIN exactly once in its separate mode0 control. This is fault injection at the real native launch boundary, not an operating-system exhaustion claim or a source-modeled refusal. No real thread starts and no join occurs in that control. The generated guard skips the right worker and selects the authored `unstarted` label. There is no second physical launch in this lowering to deny.

The word workers do not refuse or fault in the executed cases. Their declared ordinary-refusal cleanup labels remain authored but are not claimed as separately executed controls.

## Provenance and scope

The selected issuer Git HEAD independently read as the full pin above. Tools are its existing `.lake/build/bin/vive` and `nativeC`; checking/export used VIVE_STDLIB pointing to its `std`, and compilation used its `runtime`. Core supplied the compiler-build attribution; this receiver did not reconstruct a build receipt. `ISSUER.json`, `ENVIRONMENT.json` and `outputs/commands.json` preserve the exact paths, relevant environment, complete argv, cwd, exits and raw output filenames.

`SOURCE_FREEZE.json` records the final pre-execution source freeze. Before any checking or execution, Root clarified that the held view should be read explicitly after join; the final freeze added that separate marker while retaining the first freeze note. No source changed after the final freeze.

These are finite synchronous joined-worker/owned-element executions. They do not establish arbitrary trusted-provider behavior, async cancellation, scheduling completeness or general compiler/native refinement. They remain separate from canonical4f custody qualification and Core's44084 carry. Parent retains publication ownership; this child made no Git commits or pushes.
