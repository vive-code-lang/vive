# Retained Linux word-search evidence

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `word-search-linux-20261113.tar.gz`: 152 files, 1,486,529 uncompressed
bytes and 337,096 compressed bytes. SHA256:
`cb3a4e0a6fe0d92d1fecb85a46d42e8ab7a96fa0ee01cea39f330a4f0fe1cce2`.

```sh
python3 scripts/artifacts.py restore word-search-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/word-search-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/word-search-linux-20261113
```

Upload, independent fresh download, exact archive/member byte/mode/digest checks,
standard catalog restore and optimized saved inspection all exit 0. The small
reader checks complete result records, actual command exits, frozen expectations
and cleanup; it runs no target tool. No new corruption campaign, benchmark or
baseline replay was performed for retention.

The 16 manual sorted-span histories, contract and Core adapter are byte-identical
to `4407ed186`. Source implementation is `72a4306ed`, recovery `b9cb34150`,
integrated through `dd060675d`. Both first-attempt runs hold `65f74ddd8` plus
captured new test files, with exact per-phase input/compiler/tool snapshots.
This is not clean-commit runtime provenance. The Source report names the exact
prior passing Core report; the Core control ran before the Source policy was
authored. Subsequent imported JSON changes do not relabel these tools or runs.

Core passes 16 Reference / 32 native observations and seven commands. Source
passes 32 Reference / 64 native observations across inline/shared requests and
17 commands, including normal check/API/dependency context. Both process exit
sidecars are 0 and all saved commands exit 0. Missing/Found tags, both indices,
full-word values and unchanged backing match the same 16 independent answers;
route repetitions do not add histories. Native profiles are GCC O0/O3.

Paired-spec write/check stdout and stderr are retained. Their actual exits were
reported as 0 by the integration owner; no standalone exit sidecars exist for
those two checks, and the reader only checks the saved summaries.

All six owned executables were retired: 131,632 logical / 135,168 allocated
bytes. No Rust output was produced; shared active Core Lean tools/cache remain
retained. No compiled binary, build cache or private configuration is archived.
Sorted unsigned input remains a workload precondition, not a checked type
property. These receipts establish no native theorem, timing/size/performance
win, minimum whole-agent2x gate or deployment result. The separate
[Darwin receiver](DARWIN.md) retains its own tools, revisions and observations.
[Compact Linux summary](results/summary.json).
