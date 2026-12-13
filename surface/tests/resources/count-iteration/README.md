# Count loops with checked resource custody
The [current client](current.vive) reads a file with a count supplied by
the caller or by the first read. It reports a read error and a close error
separately, even when either code is zero. Run the 20 retained histories
and 16 cases with a provider-supplied count using the original file observer
and Reference model.

```sh
python3 -m unittest surface.tests.component.test_count_resource_source
```

## Historical packet

This R1 packet was **preregistered before implementation**. It pairs
concrete count-loop sources with independently written while controls and literal
behavioral expectations. Read [the contract](CONTRACT.md) before changing admission.

- [69 intended histories](PROVENANCE.json): legacy20, bound16, endpoint arithmetic6,
  owning zero-exit6, nested13, additive payload3 and M1 migration5.
- [36 refusal sources](rejections/cases.json), separating custody errors from
  deliberately unsupported composition profiles.
- [Admission migration](ADMISSION.md): preserve the original scalar-only packet
  while intentionally admitting its safe unused-resource example with a provider.
- [Observer requirements](OBSERVERS.md): actual native files/handles and output
  sentinels remain distinct from scripted Reference read positions.
- [Historical while control](preserved/while.vive) and [unchanged twenty literals](preserved/cases.json).
- [Explicit provider setup correction](migration/setup-correction.json): retain
  the old dependency and select its already reviewed marker-only migration;
  no new R1 failure or pass is implied by this static review.

The base packet is frozen at `7a9aa1b85`. Separate additions cover
[preheader acquirers](acquirers/README.md) (six histories / six refusals) and
[representation roles](representations/README.md) (four admission cases). Later additive
cohorts and explicit corrections retain their own identity. The [existing while/provider/API prerequisites](../../../../docs/research/results/surface-count-resource/summary.json)
pass at Source/tools `2740fa23b`: 12 controls, six providers, 48 commands and
203 Git operations, with exact manual M1 APIs. Bounded candidate admission is
implemented at `ee1412834`, with 1,643 Python tests and paired D90/C101. The
committed generated-client gate now passes at Source `df1622d50` / actual Core
`a60355743`: 300 client Reference / 900 native observations, three separate
adapter controls, 108 builds/retirements and 45 refusals. Independent normal and
optimized audits verify all 643 artifacts and reject 23 corruptions each.
[Scope and exact evidence](../../../../docs/research/results/surface-count-resource/runtime-summary.json)
The [scripted input adapter](REFERENCE.md) keeps attempts and read position
separate and faults when its finite limits are exceeded. The [native observer](NATIVE.md)
passes its separate committed C-stub controls: 278 ordinary observations and
nine independent libc audits, with all nine outputs retired. The
[summary and release-backed evidence](../../../../docs/research/results/surface-count-resource/observer-summary.json)
retain the first failed cleanup attempt and its focused correction. These
controls qualify the observer, not generated Surface/Core clients. Preserve all resource
profiles, including SSH, and keep failure-scope
composition outside this first stage.

## Run the frozen full-flow gate

Build Core's pinned tools and record the actual source revision before running:

```sh
VIVE_CHECKPOINT=$(git rev-parse HEAD)
(cd core && lake build vive nativeC nativeOwn declarations)
python3 surface/tests/resources/count-iteration/runtime.py \
  --artifacts "$PWD/.local/count-resource-R1-01" \
  --source-revision "$VIVE_CHECKPOINT" \
  --core-tools-built-from "$VIVE_CHECKPOINT" \
  --lake "$(command -v lake)"
```

Use a fresh ignored directory and a clean guarded source tree. Keep the local
HEAD, tools and protected inputs unchanged until the process exits. The driver
records every stage and preserves incomplete or failed runs. It requires all
300 client Reference observations, three separate adapter controls, 900 native
observations at O0/O2/fatal sanitizers, 108 C builds and 45 Source refusals before
sealing. The Reference clients are reversible import-only projections of the
36 fresh Source emissions; they are not 300 additional Source compilations.
All native outputs retire after their final consumers.

The driver and its pure contract/ABI/projection/Fault tests are implemented and
the finite primary replay passes. To audit its sealed raw report with its original
physical artifacts, run `python3 audit.py --report /absolute/path/to/report.json`
from this directory. The auditor binds the original validator/helper sources to
their immutable Git objects and never reruns targets.

`python3 first_guard.py --report /absolute/path/to/report.json` separately
checks the two retained legacy products. On both ordinary read exits, the first
instruction must guard the fresh payload against its declared `0..63` domain
at the original Source call location. Four widened-guard corruptions must fail
even if a later check could hide the error. This recognizes one reviewed emitted
shape; it neither runs targets nor qualifies general cleanup or native refinement.

The separate [high-bit/guard follow-up](supplement/README.md),
[admitted wrong programs](counterfeits/README.md) and
[normal editor/context/freshness replay](normal-tools/README.md) now pass at their
own recorded pins. They preserve the original 75 histories and 45 refusals.
Broader resource, native-refinement, performance and complete-agent efficiency
gates remain open. The [next source-cost diagnostic](../../../authoring/count-resource/PLAN.md)
requires a qualified compact handwritten Core control before counting.
