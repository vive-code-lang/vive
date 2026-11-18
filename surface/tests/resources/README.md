# Synchronous resource contract controls

This directory contains hand-authored Core controls and bounded Source
qualifications. The original `pair.vive` below remains hand-authored Core, not
Surface output. Later Source profiles reuse the checked operations and keep
scripted/model observations separate from real host events.

- [One opaque owner](owned/README.md) and [nested transitions](nested/transitions/README.md): explicit settlement and modeled-trap cleanup.
- [Commit tickets](commit-ticket/README.md): local release versus uncertain external completion.
- [Buffered writer](buffered-writer/README.md): pending data on pre-write refusal and consuming terminal errors.

These profiles do not qualify every resource family, asynchronous finalization or
general native refinement. See [current Surface state](../../STATE.md).

The paired client opens two cursors, reads one byte from each and closes in reverse acquisition order. An unsuccessful second acquisition closes only the first cursor. EOF or either close error still discharges every acquired cursor once. The exported result is published only when the reads and both closes succeed.

The retry client distinguishes two contracts: `cursor_try_destroy` may refuse while retaining custody; `cursor_destroy` consumes on both success and error. Retrying a consumed close must be rejected statically. Reading after a retained refusal is permitted. These are separate outcome policies, not a universal rule for SSH, transactions, workers or other resource families.

`cases.json` fixes literal expected outcomes and adapter event order before the native test harness is implemented. Inputs refer to bytes `[11, 23, 37, 49]`. The controlled host will use actual read-only files and record acquisition, reads and closure. `fail_open` identifies an acquisition attempt; `fail_close` identifies the acquired handle. A simulated close error occurs after consuming that handle. A try-close refusal occurs before any close and preserves the same handle. This is test injection, not evidence of a particular OS error.

The fixture passes Core source admission. `replay.py` exercises all 12 scenarios at `-O0`, `-O2` and with AddressSanitizer/UndefinedBehaviorSanitizer, using the actual files opened by `adapter.c`. Clang and GCC each passed 36 native observations. The runner also rejects four custody violations (including abandoning the owner returned on close refusal), missing and incorrect host grants, and reference execution of foreign leaves. An admitted mutation reverses finalization order while preserving the scalar output and leak count; the independent event oracle detects it.

```sh
python3 surface/tests/resources/replay.py --cc clang --artifacts /tmp/surface-resource-clang --report /tmp/surface-resource-clang.json
python3 surface/tests/resources/replay.py --cc gcc --artifacts /tmp/surface-resource-gcc --report /tmp/surface-resource-gcc.json
```

Build Core's pinned `vive` and `nativeC` first and use fresh artifact directories. Missing compilers or sanitizers fail. The initially attempted negative-fixture imports were absolute, which selected the wrong Core path; the runner now emits required relative imports. That harness failure remains separate from the passing runs.

The result still does not establish a Surface resource connector. These clients deliberately expose one coarse failure outcome; a richer Surface API must declare how primary and cleanup errors combine. The accepted try-close path treats an unexpected OS close failure as a harness error, rather than falsely reporting retained custody. The trusted adapter remains responsible for the actual external action and accurate outcomes; these finite checks do not prove a foreign provider, concurrency policy or every resource family.

The [retained observations](../../../docs/spec/results/surface-resources.json) record both compiler runs against the frozen cases. They identify their Git bases and preserve the absence of Surface generation and foreign reference execution.

## Checked reference control

`model.py` supplies a checked Core provider from the same input bytes, acquisition identities and refusal controls. The client body stays unchanged; only its provider import changes. The model never reads `expected` outcomes. Each of the 12 cases also passes the public Core reference interpreter with the modeled provider. A separate input-sensitivity control changes the first byte from 11 to 12: both the actual file reader and the checked model change the sum from 34 to 35. This later control is identified separately from the frozen corpus.

The finite script identifies acquisition attempts by distinct starting offsets and rejects ambiguous repeated offsets. It models scalar success/error results and custody, not a general filesystem or handle allocator. Native adapter event traces independently check the exact cleanup order and counts; the reference run does not claim those external observations. Replacing the provider is an explicit model boundary, not permission for reference execution to run arbitrary trusted foreign code.

## Operation and cleanup errors

[`cleanup-policy.json`](cleanup-policy.json) freezes eight additional expectations for the reviewed library policy: successful work and cleanup, read failure alone, cleanup failure alone, and both failures. `ReadAndCleanup` retains the two payloads in operation order. Zero is a valid error payload, not a success sentinel. A consuming finalizer runs exactly once, including after a read error and when finalization itself reports an error.

`cleanup-policy.vive` now exercises those cases through a **hand-authored Core client and checked provider model**. `cleanup_replay.py` compares the named outputs with the frozen observations in reference execution and native O0/O2/ASan+UBSan. Clang and GCC each passed eight reference and 24 native observations. Three rejection controls abandon a live resource after read failure or retry a consumed finalizer after success/error. Four admitted mutations lose the cleanup error, swap the two errors, mistake zero for success or miscount finalization; the independent observations detect each one.

```sh
python3 surface/tests/resources/cleanup_replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/cleanup-policy --report /tmp/cleanup-policy.json
```

The control exports five words: variant tag, primary payload, secondary payload, modeled event trace and finalization count. Tags are `0=Ok`, `1=Read`, `2=Cleanup`, `3=ReadAndCleanup`; only the last has two payloads. The decimal trace records `1=acquire`, `2=read-ok`, `3=read-error`, `4=close-ok`, `5=close-error`. This checks modeled outcome order, not every payload event or external OS effects. The earlier actual-file adapter traces remain separate evidence. See the [verified summary](../../../docs/spec/results/surface-cleanup-policy.json).

This is a prerequisite for generated cleanup, not a Surface implementation or production error representation. Core's structural resource fields permit raw unpacking, so these checks do not establish a general obligation to invoke a particular finalizer. Scalar Result locals and exhaustive matching now have separate generated Surface evidence. Records and generated cleanup remain pending. Actual machine faults are outside this ordinary-result policy. The earlier acquisition/refusal/custody controls and other resource profiles, including SSH, remain intact.

## Early returns and modeled traps

[`exit-policy.json`](exit-policy.json) freezes 13 independent observations before the next control implementation. It separates early success/error returns, acquisition refusal, and modeled domain traps before acquisition, after acquisition and after a read. These now run through **hand-authored Core controls**, not generated Surface cleanup. The selected policy admits one synchronous owner and a finalizer that consumes on both ordinary exits.

An early return evaluates its value before cleanup; cleanup failure can replace success or pair with an ordinary operation error. A modeled trap still finalizes an acquired owner once, then propagates as a trap with caller outputs unpublished. A close failure remains observable in the provider event trace; it is not silently converted into an ordinary result. Zero remains a valid error payload. Actual machine faults, process death, suspension, cancellation and remote cooperation require separate witnesses and are outside this synchronous control.

[`interface-facts.json`](interface-facts.json) records independent expectations for the existing cursor library: formal declaration order, resolved types, entry occupancy, and each ordinary exit's occupancy. It is not a proposed query schema. The Core team owns the checked declaration projection and import visibility; Surface will consume that query without duplicating ownership analysis. A private resource identity must remain usable in a public signature without exposing its representation. Neither ordinary exit mask specifies trap cleanup.

`exit-policy.vive` is the client. Its imported provider owns the opaque resource representation; the client cannot unpack it. `exit_policy_model.py` supplies a checked finite provider using only external control inputs, never the expected results or client flow. All 13 reference outcomes pass. `exit-policy-foreign.vive` and `exit-policy-adapter.c` perform real stdio acquisition/read/close and observe external events independently. Clang and GCC each passed 39 native observations at O0, O2 and ASan/UBSan. Each trap leaves all three caller output sentinels unchanged, including when closing reports an error.

Six custody/privacy violations reject: abandonment after an operation error or modeled trap, retry after either consumed close outcome, unpacking a foreign resource, and abandoning a retained refusal. Missing/wrong host grants and foreign reference execution also reject. Six admitted mutants are detected: premature success publication, lost/swapped errors, zero treated as success, reading on an early return, and converting a trap into an ordinary result. The representation is opaque to importing clients; the provider and its foreign actions remain trusted. This is finite control evidence, not a general finalization theorem.

```sh
python3 surface/tests/resources/exit_policy_replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/resource-exits --report /tmp/resource-exits.json
```

Use fresh artifact paths and built Core tools. The literal-integrity tests alone do not establish execution. The earlier nested LIFO controls, retained-refusal contract and all 24 resource profiles remain separate evidence and requirements. Generated Surface cleanup, interface-query consumption and asynchronous cancellation remain pending.

The [resource-exit report](../../../docs/spec/results/surface-resource-exits.json) retains the replay bases, observations and mutations. Core tools were rebuilt after the incoming frontend/optimizer moves at `7088d5c`, and both compiler matrices were repeated.

## Pure scalar sites with ordinary duty lists

The [ordinary-list qualification](ordinary-duty-matches/QUALIFIED.md) records
S-OUTCOME-019: no additional match-specific count cap, while each already-admitted
duty retains its ordinary eligibility and exact ordered state. Eight contextual
histories exercise success and traps before/after partial/full settlement at two
and three owners. The real native file observer is distinct from older pure-model
publication-only evidence. Existing owner limits and broader profile fences stay
in force; keep/replace failure scopes remain a separate next experiment.
