# Independent qualification of the controls

These are Root's separately executed checks on 2026-11-04 UTC. They retain
their own input snapshots and compiler receipts; they do not relabel either
researcher's historical experiments or establish a new Vive implementation.

## Transport replay

The [lossless structured report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/object-model/root/astra-replay.json.gz) records 67 command
receipts, thirteen successful runtime invocations and three intended compiler
rejections. The exact runner/expectation/source snapshot hashes correspond to
the [Astra packet](../astra/README.md). Installed rustc 1.87.0 / LLVM 20.1.1,
Clang 18.1.8 and GNU binutils 2.43.0 were used on x86-64 Linux.

The runtime controls cover copy/Clone/move/Drop, identity and callback mutation,
small and larger cross-crate leaves, an opaque shared library, C++ move casts
and moving a pinned handle. In the O3/no-LTO artifact, `probe_plain`,
`probe_hinted` and `probe_generic` alias the same five-byte arithmetic body.
The larger loop keeps its opaque call without inline metadata/LTO. These are
code-generation observations, not timing measurements or universal guarantees.

Every compiler/runtime receipt, full symbol stdout and selected authored
assembly blocks are retained. Full generated executable/runtime disassembly
remains an explicitly omitted build artifact, with its original digest in the
report. IR and input manifests are included. Paths are normalized placeholders;
normalization is not a new run. Actual source snapshots remain outside the
retired build directory. Cleanup recovered 32,923,648 allocated bytes after
checking active consumers; the report keeps the earlier end-of-run status and
the later cleanup receipt separately.

The [failure controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/object-model/root/replay-failures.json.gz) separately verify missing-tool,
malformed-expectation and interrupted-child paths. A controlled fake compiler
exists only to test interruption/output capture; it is not language evidence.
Both stdout/stderr survive SIGINT, the process group is terminated and its child
is reaped. The [historical driver text](failure-controls.historical.py.txt) is
inert evidence, not an advertised relocatable replay command.

## Existing Core summary solver

The [oracle](formal-plan/oracle.py) independently enumerates closed subsets of
positive dependency constraints. Their union is greatest for this fragment;
it does not reproduce Core's pruning algorithm. The [Lean receiver](formal-plan/Probe.lean)
calls the actual imported `Vive.Core.FormalPlan.solve`.

The [frozen input tape](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/object-model/root/formal-plan/cases.json.gz) has 33,032 exhaustive
configurations on one to three base procedures, one candidate position each
and an unknown dependency edge, plus ten named literal controls repeating
selected configurations. The receiver performs 99,126 actual solver queries:
original declaration order, reversed order, and one unrelated added candidate.
All match. Added nodes exercise selected four-procedure graphs, not exhaustive
four-procedure coverage.

The always-empty answer differs on 6,343 records and retaining every candidate
differs on 26,007. Empty is still a conservative closed plan; this illustrates
why a closure theorem alone is not a greatestness/completeness theorem. The
[invocation receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/object-model/root/formal-plan/receipt.json) preserves source/tool revisions
and the actual process output. Astra statically checked the oracle construction
and scope; it did not rerun these counts.

To repeat into a fresh copy of this directory using Core's pinned Lake:

```sh
python3 oracle.py
cd /path/to/vive/core
/path/to/lake env lean --run /fresh/probe/Probe.lean /fresh/probe/cases.json
```

The oracle refuses to overwrite `cases.json`. Preserve the compressed original
tape before generating a comparison. This is finite abstract-solver evidence,
not source-language admission, native semantics, a general proof, or a useful
missed-promotion case justifying another compiler pass.
