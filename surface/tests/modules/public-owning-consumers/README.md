# Checking an argument before or after a flush

The [writer policy](policy.vive) re-exports the factory and two nominal
types. `consume` takes a dirty writer, flushes it and finishes the
outcome. `finish` takes an already selected outcome.

The [client](client.vive) has its own `Guard` domain. Converting the
argument to `p.Guard` can refuse before the call takes the owner. In
`before`, the caller must then discard the queued bytes. In `after`,
the flush has already happened. Cleanup must select the terminal
operation for the returned state.

Run the checks from the repository root after building the tools.

```sh
python3 -m unittest surface.tests.component.test_public_owning_consumers
python3 -m surface.tests.envelope_cases
```

The shared [replay](../../envelope_cases.py) runs the [original rows](CASES.json)
through both routes and two scalar observers. Then it changes only the
policy's guard to admit 0 and checks the eight
[narrowed cases](argument-domain/CASES.json). C compares the whole
file and event record against the original actor expectations.
Reference checks scripted replies, results, faults and held elements.
A successful public relay does not grant the caller permission to
construct a sealed variant or to pass an identically named resource
from another provider.

## Earlier qualification

The [draft recipes](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/public-owning-consumers)
and measurements below describe the original API, bounds and
restrictions of that experiment.

The bounded implementation permits closed public Source-only policy bodies over
one explicitly taken checked stored named sum. Existing shape, nominal/provider
mapping, one-owner/scalar limits and finalizer authority are unchanged; native
owning entry still refuses. The original private profile and its frozen public
refusal remain historical controls, with the separate public promotion tested.

The frozen experiment is in CONTRACT.md and its SHA256 manifest. Baseline at
091cf1f03 has 18 expected statuses: 11 successful control/API/Core operations and
seven candidate profile refusals. The implementation now passes 71 focused admission/API methods and a separate
590-command full-flow gate at `c4e3e97f0` / tools `876cc78d8`: 104 Reference /
208 full native observations over the same 13 retained contexts, two clients,
both call modes and O0/O2. Eight APIs and four provider-bound read contexts pass.
Native-entry refusals (8 wrapper exit 2) and trust refusals (8 renderer exit 1)
remain separate from 574 successful commands. All 16 owned executables were
retired after consumers. See [QUALIFIED.json](QUALIFIED.json). [Immutable evidence](../../../../docs/research/results/public-owning-consumers-linux-20261117.json)
is release/download/restore verified; complete edit/freshness and cost gates remain open. No new Core instruction, representation or host grant is introduced.

## Normal editor and actual saved phases

The separate [editor gate](EDITOR-QUALIFIED.json) passes 39 expected normal-tool
statuses at `9e6d4027c`: checked inspection, two unchanged-API stale refusals,
fresh dependency bounds, exact client-A-only publication, Core admission and
byte/API/revision restoration. It saves four actual Source graph phases.

Their independent replay at `35f39076e` / tools `876cc78d8` passes 322 expected
statuses, 40 Reference / 80 complete native observations, both call strategies
and O0/O2. Edited A publishes 0 or 7 while unchanged B still traps; restored
snapshots trap again. Narrowed control discards before flushing, while candidate
cleanup follows its already-selected outcome. Full effects are compared against
[frozen argument-domain actors](argument-domain/CONTRACT.md); terminal counts
establish no independent helper-entry marker or caller/callee transfer proof.
Candidate snapshots come from the editor, while control is a fresh runtime-only
lane. Phase publication oracles explicitly froze after normal/Core admission and
before native replay. [Immutable editor evidence](../../../../docs/research/results/public-policy-editor-linux-20261117.json) is release/download/restore verified. This bounded result
establishes no general editor correctness, captured-worker/facts-basis authority,
whole-agent cost, current full suite or native theorem.

The [stored-payload causal correction](../../../../docs/research/stored-payload-guard-correction.md)
supersedes historical Code64-before-helper descriptions in the frozen packet,
receiver prose and retained result metadata. Recorded words, actor effects,
statuses and qualification counts are unchanged; opaque stored transfer itself
does not refine selected scalar fields.
