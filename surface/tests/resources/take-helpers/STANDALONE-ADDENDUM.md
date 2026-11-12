# Standalone metadata correction — November 12, 2026

The frozen Source has no imports and declares a private resource, so it uses
the established standalone Checked contract. The initial harness incorrectly
assumed linked-module presentation. Exact pre-correction harness bytes (including
the two subsequently authorized additive methods) remain in
`original-module-metadata-expectations.py.txt`; a clearly named reconstructed
initial ten-method edition preserves those earlier expectations separately.
Root's first failure log is copied verbatim to
`first-standalone-metadata-failure.stderr`.

Existing `test_scalar_pipeline.py` SourceContracts selected-API tests require
raw domain names and a closed selected contract. Existing direct collection
fixtures/identity tests use raw resource names. The corresponding source-derived
expectations here are Count/Item/Done, Report and Numbers, not application-prefixed
names. Full standalone API retrieval retains all six declared domains; selected
run API retains Count/Item/Done. Both retain module=application. All numeric
ranges, scalar signature types and Report variant payloads come from the literal
Source and are unchanged. Resource binding/function keys remain raw.

Standalone diagnostic tokens have no module-graph filename. Tests now require
source=None and positive line/column positions, preserving every frozen refusal
code. Standalone emitted maps likewise have no per-module source label; Core
line bounds and Source line/column checks remain exact. The separate genuinely
imported public-helper negative still requires ownerlib.vive attribution.

The older-owner additive is complete in additive/, with three manual histories
and a public-contract-valid imported public take-body negative. Original frozen
Sources/CASES and all runtime words remain untouched. No compiler implementation
was read or executed; only AST validation followed the metadata correction.
