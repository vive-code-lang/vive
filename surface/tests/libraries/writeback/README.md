# Scalar argument writeback isolation

[The client](observe.vive) calls a Core procedure that overwrites a
scalar argument. An edited helper also receives an explicit local copy.
Both exits carry the caller’s original value alongside the provider’s
fresh result.

Run `python3 -m unittest surface.tests.component.test_library_calls` from
the repository root. See [checked calls](../README.md) for a command-line example.

## Original study

The following receipts and commands apply to the earlier prototype interface.

These are postimplementation holdouts for the existing S-LIBRARY-001 value
contract. The source and literal expectations are frozen before their replay
harness; they do not establish a new language feature or a native proof.

A Core helper intentionally shifts its input in place. Surface must retain its
caller value on both ordinary exits while returning the helper's new payload.
A second helper writes two formals passed the same Surface local; distinct
argument snapshots must preserve the independent values. A nested Surface helper
assigns its own parameter before calling Core, without modifying its caller.

The 32 literal cases include input-domain failures, an invalid Core result after
a write, a private-helper arithmetic trap and upper-word transport values. A
separate direct Core witness must expose writeback on success and refusal. This
prevents interpreting Surface isolation as a change to Core semantics. An
admitted wrong-code variant will bypass one snapshot, and a second variant will
alias two writing Core formals; the first must disagree with the oracle and the
second must fail Core admission.

The existing 176-case word-library oracle remains unchanged. General borrowed
`view`/`edit` admission, mutable references, resources, native faults and external
side-effect rollback are outside this fixture. The current scalar bridge accepts
writing Core formals because it supplies value copies; it does not classify them
as read-only. Clang and GCC each pass 64 Surface reference /192 native observations
(two call strategies, O0/O2/ASan+UBSan), plus three direct Core observations per
reference/native profile. The snapshot-bypass mutation passes Core admission but
changes the caller's value on both ordinary exits. Reusing one writing slot for
two Core formals rejects specifically because the target may write back.

[Retained observations](../../../../docs/spec/results/surface-writeback.json)
record the actual source/tool bases. `test_writeback_evidence.py` checks every
observation, coverage and control against the literal corpus; corruption tests
reject changed values/inputs, missing sanitizer evidence, duplicate groups and
false mutation/refusal claims. This is finite behavior evidence, not a proof of
the emitter, C renderer, native compiler or all parameter shapes.

```sh
python3 surface/tests/libraries/writeback/replay.py \
  --lake /path/to/pinned/lake --cc clang \
  --core-tools-built-from BUILD_COMMIT \
  --artifacts /tmp/vive-writeback-clang --report /tmp/vive-writeback-clang.json
```

Build the actual Core tools first; the supplied revision is recorded and checked
against relevant source, not treated as binary attestation. Use a fresh artifact
directory for each run. The native observer checks all output sentinels on trap.
