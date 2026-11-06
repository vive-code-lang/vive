# Normal For-latch qualification

`runtime.py` checks the frozen finite scalar/writeback corpus against the real
Surface, Core, Reference and native C paths. Six pure planning/codec checks pass
normally and with optimized Python; they launch no language target. Runtime
qualification now passes at the [recorded original pins](../../../../docs/research/results/surface-for-latch/summary.json):
guarded Source `c95bbff53`, candidate `7f86a3e42`, actual Core build `d849cd99a`.

The immutable fixture revision is
`352bc8e73f4b534e47fd8f2cbcdb916f50dc438b`. It preserves the 24 scalar and one
separate writeback literals. The earlier reserved helper name `sum` caused a
real Source preflight failure; Root changed only that helper and its three calls
to `sum_before`. Preserve preflight 01 and successful Source-only preflight 02
separately. Neither preflight establishes behavior. The original literal,
refusal and provider/client bytes were not changed to match target answers.

The producer groups by 15 main entries plus the separate writeback `run` entry,
then emits each through actual Surface inline and shared modes. The exact plan
has 432 top-level process actors: two versions, two Source checks, 16 independent
Source API checks, four specific Source refusals, 33 Core checks and snapshots,
32 actual Surface emissions, 32 Reference batches containing 50 observations,
32 C exports, 96 C builds and 150 native observations. The writeback provider is
ordinary checked Core, not a scripted or foreign substitute. Its mutable scalar
formal and both ordinary result masks are checked explicitly.

Each generated graph is checked, snapshotted and matched against its retained
source closure. The existing public scalar declaration and C ABI checks are
reused. Reference output must match the authored `inputs/ok/words/fault` objects
exactly; true Fault, fuel exhaustion, process failure and timeout cannot become
ordinary false. The typed native caller reports actual output places initialized
to 91. A false callable return must leave that sentinel unchanged, while true
zero remains a separate outcome. Native stdout has no invented Fault field.

Root explicitly reviewed the restored integrated Core build receipt at
`docs/research/results/surface-count-resource/core-integration/report.json`:
actual source `d849cd99a4ea858dd157f01205877370f6e8599e`, Core tree
`e6ddfac4a3e3a23ee3cd062c166caba765d748ad`, six completed build targets.
The runner requires that receipt, retains it, checks its reviewed tuple and
command success, checks the Git Core delta, and guards the physical current
tools before and after actors. This is explicit recorded provenance review,
not a new build or a cryptographic binary-to-source claim. There is no historical
`a603` identity prerequisite.

The runner inherits the public receiver's reviewed atomic writes, file/Git
recording, retirement and binary identity utilities. Its constructor, setup,
historical tool baseline and guards are replaced. The original safe active-consumer inspection and bounded
exact-error retry behavior remain unchanged. Every one of the 96 owned C outputs
is retired after its entry/profile's last row. Persistent unknown consumers or
identity changes fail and retain the output. Atomic write-ahead receipts preserve
the first setup/actor/cleanup failure, captured streams and all retired-byte
facts. No source literal is updated after observations.

Required arguments are:

```text
--artifacts FRESH_CANONICAL_LOCAL_DIRECTORY
--source-revision COMMITTED_PRODUCER_AND_COMPILER_REVISION
--fixture-revision 352bc8e73f4b534e47fd8f2cbcdb916f50dc438b
--core-tools-built-from d849cd99a4ea858dd157f01205877370f6e8599e
--build-report RESTORED_CORE_INTEGRATION_REPORT
--lake PINNED_LAKE
--phase baseline|candidate
```

`--cc` defaults to Clang. The fresh output's parent must already exist under
the ignored `.local/` tree. Promote and commit the producer before executing;
it binds its own source and every helper to the supplied Source revision. Root
must hold HEAD, compiler/provider/helper inputs and tools during the run. The
first run is a baseline with the existing guards retained. The phase label alone
does not prove which instructions an optimizer retained or removed.

The pure checks cover exact grouping/counts, actual ABI utility drift rejection,
independent API drift rejection, false-output sentinel sensitivity, explicit
Reference Fault sensitivity and exact retirement reuse. They import no compiler
and launch no processes. Both actual campaigns complete the plan above; the
historically pinned producer does not accept a newer Core build by label. No generic range
certificate, native theorem, final MAX32 latch execution, speed, size, source-token
or whole-agent result follows from this finite corpus.

Keep implementation and evidence in focused Conventional Commits. The runner
checks committed inputs and rejects an unreviewed Surface namespace initializer.
Publish raw receipts through the evidence catalog and retain the first failure;
keep authored fixtures, producer, independent literals and concise findings in Git.

## Restrict the actual artifact difference

`compare.py` checks two already emitted Core/map pairs; it never performs the
optimization. Its standalone string-free fixture profile recognizes only the
mapped guarded unit latch and requires all other Core bytes and Source map
metadata to remain identical, with line renumbering for the deleted rows.
Unknown shapes are unsupported. This is an artifact restriction, not a
Binding/dominance/call-write/range/native certificate.

```sh
python3 surface/tests/count-iteration/latch/artifact_checks.py \
  --baseline-report /path/to/completed/guarded/report.json
python3 surface/tests/count-iteration/latch/compare.py \
  --source /path/to/frozen/program.vive \
  --before-core /path/to/before/generated.vive --before-map /path/to/before/source-map.json \
  --after-core /path/to/after/generated.vive --after-map /path/to/after/source-map.json
```

The shadow checks classify all 32 guarded baseline products and reject eight
extra-deletion/stride/route/home/map corruptions. Their after-witnesses are
synthetic comparator inputs, never an optimized compiler pass. A real candidate
needs fresh Source emissions and Reference/native execution, then the actual
before/after comparison. Preserve both original product sets.
