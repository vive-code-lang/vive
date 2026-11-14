# Structural inference lookup indices

Inference lazily reuses schema-name and record-field dictionaries within one
invocation. It retains record objects by identity and caches no evolving Type,
expression, scope or learned fact. The existing scans, order, depth checks and
64-pass bound remain. Host field lookup still uses its original first-match scan;
dictionary construction retains last-duplicate-wins behavior and first-use timing.

[Two independent probes](CASES.json), [contract](CONTRACT.md),
[chain](chain.vive) and [diamond](diamond.vive) were frozen at `3111065e4` before
implementation. Baseline instrumentation confirms both manual forecasts: three
rounds and six record-map builds. The candidate still takes three rounds with
identical per-round contracts, APIs, Core and maps, but builds that table once.
56 focused inference/record/host controls pass normally and under optimized Python.

This measures structural construction work only, not overall compile time or peak
memory. Per-invocation caches may retain more tables than the old temporary lookup.
No language grammar, inference budget, admission, Core ABI, native output, default
or whole-agent guarantee changes. [Finite native follow-up](QUALIFIED.json) passes at `f362e4fe4`: two frozen histories,
four Reference and eight generated-value-header observations (inline/shared,
O0/O2), all 34 commands and runner/supervisor exit 0. The first attempt failed
before target commands because its inventory included an unused declarations
module; the harness was corrected without changing implementation or oracles.
All 161 actual compiled imports remained unchanged; prebuilt Core provenance
remains unknown. Eight temporary ELF files retired 131,072 allocated bytes.
[Verified 42-member retention](../../../../docs/research/results/inference-index-linux.json)
includes both attempts and Source instrumentation as separate observations.
