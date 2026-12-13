# Checked nested host scalar paths

In [reads.vive](../reads.vive), `paths_repeated` follows `row.primary` for
each read. If the second value falls outside `2..=17`, the function refuses
before it reads `ready`.
Use the [current replay commands](../README.md) for fixed inputs and native
callback traces.

## Original qualification

The following results and language restrictions describe the compiler and
fixtures at the cited revisions.

S-LIBRARY-007 composes existing checked host reads through exact typed temporary
handles. `Count(row.primary.value)` guards the selected numeric domain;
`row.primary.ready` retains exact Bool. Each occurrence follows the complete
root-to-leaf path. Intermediate handles clear in reverse before numeric guards;
children never become Source values, aliases or helper actuals. Core code,
public by-value host ABI and source-review lock are unchanged.

[Contract](CONTRACT.md) `54aab7247`, [inputs](CASES.json) `b53b6d78c`,
[diagnostic adoption](DIAGNOSTICS.md) `c5b9833f2` and the eight-method Source harness
`11d977cd7` precede production integration. Fourteen original one-hop histories
are explicitly reused with nested objects; four additive manual cases cover
asymmetric Child/Twin values, a second-child domain failure and a three-step
Envelope path. Two separately native-only dynamic histories reuse the earlier
changing-word controls with full child-prefix traces.

| Gate | Actual finite result |
| --- | --- |
| New Source methods | 8 |
| Affected host methods, normal / optimized Python | 43 /43 |
| Existing record methods normal / unit methods | 98 /77 |
| Pre-code handwritten-Core/accessor baseline | 54 Reference;108 static +12 dynamic each safe/raw native |
| Candidate, both callable strategies | 36 Reference;72 static +8 dynamic each safe/raw native |
| Serial O0/O3 builds | 24 baseline +16 candidate |
| Selected APIs/fingerprints | Exact frozen closure matches |

Safe/raw routes and reused histories are separate observations, not additional
independent cases. Reference compares acyclic logical objects and scalar values;
Rust callbacks provide the separate native event observations. Actual Rust
Envelope/Root/Child/Twin objects remain backed by their original storage and
borrowed child references. Private trace state resets before each safe/raw call.
The second invalid numeric value stops before the later Bool path. The original
public entry and by-value carrier are used; false has no Source payload.

Complete recursive borrowed authority and eight-step finite paths pass Source
checking/API/both emissions; incomplete transitive authority and65steps reject.
These are Source-only controls, not cyclic Reference/native input qualification.
No borderline64step claim is made. The total semantic budget includes surrounding
expressions; tokens, generated slots and lines retain their existing limits.

The maintained [runtime helper](runtime.py) uses an explicit Lake path/output
directory, baseline phase before candidate, and the original
[observer template](observer.rs.in). The qualification producer predates its
path-only portability integration. Preserve exact producer/reports/bindings/
observer diffs/tapes/raw outputs when replaying; do not label new runs as the old
qualification. Baseline passed before the production patch; the later development
run records actual bases/working changes and is not clean-source qualification.
Raw policy/path receipts are in the [verified release packet](EVIDENCE-20261112.md).

All80 owned native outputs were retired after consumers completed:149,573,320
summed logical file bytes; allocated blocks were not measured. No Cargo cache or
new Core build was created. Shared Core Lean outputs stay for active consumers.

Indexing, slice/text paths, mutation, child storage/escape/actuals and resource
mixtures remain excluded. Getter purity, cached children and stable snapshots
are not inferred. These controls provide no physical-load/no-copy claim, general
lifetime/native theorem, speed/binary-size result or minimum2× whole-agent gain.
Parent #74 remains open for broader policies, traversal and complete costs.
