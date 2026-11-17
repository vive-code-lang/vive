# Candidate private phase runtime protocol

Prepared after independent packet dd6ebcbe0c59197894d55fe7192ca1567a95b988
and old-tool baseline unrolled0/count2/while2. This receiver is unrun. The broader
Core phase condition and Source loop admission are UNIMPLEMENTED at preparation;
Root must integrate/build/review their gates before executing this protocol.
No compiler implementation, new source authority or semantic promotion is here.

Invoke once the source/build pins are frozen:

```
python3 surface/tests/resources/iteration-local-phases/check.py \
  --output /tmp/vive-private-phases-ACTUAL-FRESH \
  --revision FULL_CURRENT_HEAD --tools-source FULL_PREBUILT_TOOL_SOURCE \
  --lake /absolute/prebuilt/lake --cc /absolute/system/cc
```

The output path must be fresh and absolute under /tmp. Before any target, plan.json
freezes exact inputs/tool stats+hashes, Git blobs, all eight literal cases, script
selectors, exact scalar API, prototype, memory guards and expected matrix. Every
command checks HEAD/tracked inputs/tool stats, has a 600s subprocess timeout and
saves actual stdout/stderr/status/duration before asserting its expected status.
Reports preserve the first failure and partial observations; actual.exit is the
receiver status. Provider Core and all eight pure provider Core checks precede
Source admission/execution. Each emitted Core is checked before execution/native
export. Before/after real declaration snapshots must match. Four missing trust
grant exports must exit1 with the established reason; all other193 commands0.

All eight frozen histories are observed in unrolled/count and inline/shared:
32 Reference, 64 native over O0/O2, eight owned native executable ELFs. While is
Source/Core component coverage only. The script and publication controls are
independent of expected objects; repeated access is not a new history. The actor
is linked exactly once per ELF. The exact four-argument scalar C entry is checked:
`bool vive_iteration_run(uint64_t,uint64_t,uint64_t*,uint64_t*)`. Both Result
words, both raw false sentinels and three interleaved canaries are observed.
Completed consumers retire only owned executable ELFs. A subprocess timeout keeps
owned outputs for investigation; no broad cache or shared output cleanup occurs.

actor.c is NEW test-only multi-generation observer code. It derives its state and
events from actual wp_* calls and script-selected callback behavior, never CASES
or expected words/events. The two logical IDs100/101 are allocated once per run
without reset between opens. Each tracks queued offers, actual modeled callback
write prefix, discarded known suffix, released uncertain tracking, terminal and
phase. Queue events record offered bytes even on refusal; only successful queue
stores them. It rejects bad handles/phases, repeated opens and double terminals.
The full JSON actor object and callback order are compared with independent CASES
literals, and wp_end requires no live instance. Captured bytes are a finite in-memory
callback model; no real OS/file/allocator proof or production writer runtime is
claimed. Old singleton W17 code is neither linked nor reset to simulate instances.

Selectors are clean0, queue-error-zero1, dirty-left-seven2, no-receipt-zero3,
release-error-seven4 and no-receipt-code64-release-error-seven5. Index0 is always
normal. Script1 actually returns false/code0 from queue while preserving Clean.
Scripts3..5 return the stored Uncertain phase and code0/64; script5 actually writes
AND logs code64 in wp_flush_outcome. Scripts4/5 release/consume then return Err7.
Selected Code64 is refined only by Source match after owner-first Uncertain
tracking; cleanup releaseErr7 preserves primary false and raw sentinels. No host
result overwrite or finalizer-count-only entry claim substitutes for this trace.

reference.py is a NEW pure Core callback-input fixture. It replaces only foreign
callbacks in the frozen explicit facade and preserves its queue/flush/terminal
bodies. Open packs handle100+index. Queue returns real Err0 for the script; flush
returns real selected tag/code including64; release returns real Err7. There are
no expected outputs/native event reads. It observes full publications and held0
through the maintained HostReference reader, not actual host callback events.

Authoritative Source gates remain per ReviewPrivatePhase: standalone/private
ordinary resources, no incoming/carried/extra owner, direct fullmatch acquisition,
exact per-call split or stored typed transfer facts, original input identity,
scalar value extras, one owner first per selected arm, full settlement at every
edge. Source nominals/finalizer origins remain distinct even where physical
mapping is noninjective; split returned-input formals and stored vacancy are
separate contracts. Helper/using/bind/operand/header/nested/public/loan/pending
and broader output permissions do not follow from this receiver. No new syntax,
family grouping, mandatory runtime, performance/token/novelty or whole-task claim.

Implementation attribution (Apache-2.0 WITH LLVM-exception; repository LICENSE/NOTICE):

- surface/tests/resources/iteration-local-transitions/check.py: blob 02d10cf98cacf279aeed41a420acceabb08d0a15, SHA256 4e948389729f6359028ccef84c49074d98b58e5476ae9b9766d0e7f07dc75532. Receiver command/guard/retirement pattern and host Result/canary constants reused; actor and callback scripts newly authored.

- surface/tests/resources/iteration-local-transitions/host.c: blob 06038635a455e2abb22c06e86169c09f1022a9b5, SHA256 038abc9b8a0cb9d80a54de4223ed3008fb811de2e3b756c20afddd6173198dd4. Receiver command/guard/retirement pattern and host Result/canary constants reused; actor and callback scripts newly authored.
