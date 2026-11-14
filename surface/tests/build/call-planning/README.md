# Bounded automatic call planning

Use `--calls auto` on a callable export or pure native-library build to avoid
expanding a small shared helper graph past the inline emitter's budgets:

```sh
./surface/vive emit-core-export surface/tests/build/call-planning/source.vive --entry deep8 --calls auto
./surface/vive build-lib surface/tests/build/call-planning/source.vive --entry deep8 --calls auto --output /tmp/vive-auto-example
```

The default stays inline. Explicit `inline` and `shared` remain exact controls.
Auto counts authored call occurrences on the reachable DAG, capped at129. Above
128 it selects shared emission directly; otherwise it tries inline and retries
shared only for three specific emission-budget failures. Typing errors, unrelated
limits, Core refusal, IO/link errors and runtime traps are never retry triggers.
All existing budgets, domain checks and publication freshness remain.

The first auto profile is pure scalar only. Records, outcomes, resources,
providers, host/views and count syntax retain their explicit strategies. Public
APIs/fingerprints and native headers stay unchanged; only auto adds selection
metadata to source maps and artifact manifests. This is a bounded strategy, not
an optimizer promising the smallest or fastest native result.

[Contract](CONTRACT.md), [six independent histories](CASES.json),
[excluded profiles](EXCLUDED.json) and [receiver](check.py). Packet `e9914b08b`
precedes implementation.52 focused tests normal/-O and12 Core checks pass; a real
deep8 library/generated-header consumer returns256. Full fixed-revision qualification passes at `3255c1246`; see below. Argument-value equality checks
positions/snapshots; it does not establish temporal callback order or call counts.

[Jeff's pinned audit](../../../../benchmarks/results/2026-11-14-compiler-scaling/README.md)
and Root's separate development probes are different inputs. Core line counts
are not token, native speed/size or whole-agent gains. Compare against strong
shared controls before drawing broader conclusions.

[Qualification](QUALIFICATION.json):six original histories produce12 Reference
and24 grouped native observations, plus one reused single-entry call. Four deep
inline/default refusals publish neither text nor maps. The unchanged oracle catches
an admitted argument swap with the exact API preserved.82 expected statuses,
runner/supervisor0; six actual internal compiler commands exit0. First harness
path-collision failure is retained separately; compiler code was unchanged.

| Mode | Library O2 | Library Os | Recorded bundle O2 | Recorded bundle Os |
| --- | ---: | ---: | ---: | ---: |
| Auto | 15,408 | 15,648 | 37,296 | 37,536 |
| Shared control | 15,408 | 15,648 | 36,507 | 36,747 |

Bytes include manifest, headers/APIs and notices in the recorded bundle totals;
this is not a full installed-deployment measurement. Auto adds789 metadata bytes
and has no library-size advantage here.12 owned ELF outputs were retired,
recovering196,608 allocated bytes; the failed attempt and development smoke have
separate cleanup receipts. All161 compiled project imports remain unchanged;
prebuilt Core build provenance stays unknown. [Verified raw retention](../../../../docs/research/results/call-planning-linux.json)
has281 members, preserving the failed and corrected attempts separately.
