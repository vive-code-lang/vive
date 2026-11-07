# Counted byte-view context and body editing

This separate gate passes at `078fe6627`: 54 ordinary tool calls with ten precise
refusals, followed by the actual edited file's one Reference and six native
observations. All three binaries are retired. The [frozen contract](CONTRACT.md)
and [literal packet](case.json) precede target feedback at `198f5645b`. The
[Root approval](prerequisite.json) selects the completed runtime report; it grants
no public facts or captured-worker authority.

[normal_tools.py](normal_tools.py) checks both declaration engines, complete and
selected APIs, dependency-aware context in all three formats, an actual atomic
body edit and five precise refusals per engine. The 54 ordinary calls
remain distinct from the edited-path runtime. Source-only context revisions and
provider-bound edit revisions have different meanings; provider-only byte edits
must invalidate edit tokens even when context and public contracts stay equal.

The receiver then passes its unmodified compiled-engine output to the reviewed
`runtime.py --edited-source ... --edited-provider ...` mode. That mode accepts
only the exact frozen U02/provider bytes and reports a separately named reused
history: one Reference and six native observations, three owned outputs when
both admitted products have identical bytes. The default runtime cohort stays
separate. No new Source syntax, Core operation or ABI is introduced.

After restoring `count-bytes` evidence and freezing the receiver revision:

```sh
.venv/bin/python -B surface/tests/count-iteration/bytes/normal-tools/normal_tools.py \
  --source-revision PRODUCER_FULL_GIT \
  --case-git 198f5645b2392ea7c30226c45f5c8a8ed412d6af \
  --prerequisite-git 198f5645b2392ea7c30226c45f5c8a8ed412d6af \
  --core-review-git 4b67137d0de787cd0da14a52b8a7730a87bc94ec \
  --lake /absolute/path/to/lake \
  --build-report /absolute/path/to/actual-build.json \
  --runtime-root surface/tests/count-iteration/bytes/results/raw/run \
  --artifacts .local/count-bytes-normal-tools-01
```

Missing prerequisites, tool failures and unexpected refusals fail the run. Keep
first failures, actual paths/bytes, whole replies and owned-output retirement.
These finite checks cover the frozen profile. General lifecycle safety, a native
theorem and the token floor remain open.

The first `b7b1de1ff` attempt passed the tool checks and edited runtime, then
correctly failed the parent workspace guard: the receiver placed provider
snapshot metadata in the edit workspace. The correction moves that diagnostic
to owned results. The original failure is retained; the fresh passing attempt
keeps the original answers and workspace checks. The [retained summary](results/summary.json)
links both immutable assets in the private
[evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05).
All 425 primary and nine verification members restore with exact bytes and
permissions; the downloaded bounded recount checks all 304 streams and preserves
the failed parent separately.

```sh
python3 scripts/artifacts.py restore count-bytes-tools --from release
```
