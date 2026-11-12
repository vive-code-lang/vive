# Source-map expectation correction — November 12, 2026

The original independent harness incorrectly required a source-map entry for
every loaded module. Its exact initial bytes remain in
`test_count_imported_helpers.original-map-all-modules.py`; Root's first run is
copied verbatim to `first-map-failure.stderr` (six map-only failures).

Authored-source review identifies the correct executable source roles:
`source.vive` contains run and, for P01, its private count helper. P03/P05 call
`policy.fill`, so those bodies additionally map to `policy.vive`. The imported
`bag.vive` supplies provider declarations; calls belong to calling Source sites.
Its ordinary while fill body is never called by these clients. Loading that
body for admission does not require emitting it into the selected run export.

The reviewed exact source sets are therefore {source.vive} for P01 and
{source.vive, policy.vive} for P03/P05 in both emission strategies. Logical-path,
line/column, Core-line bounds, public operation presence, API, custody, refusal,
fixture and reused behavior oracles are unchanged. No compiler implementation
was inspected or executed by this author. AST parsing only after this correction.
