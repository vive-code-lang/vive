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
deep8 library/generated-header consumer returns256. Full fixed-revision native/
packaging and O2/Os size observations are pending. Argument-value equality checks
positions/snapshots; it does not establish temporal callback order or call counts.

[Jeff's pinned audit](../../../../benchmarks/results/2026-11-14-compiler-scaling/README.md)
and Root's separate development probes are different inputs. Core line counts
are not token, native speed/size or whole-agent gains. Compare against strong
shared controls before drawing broader conclusions.
