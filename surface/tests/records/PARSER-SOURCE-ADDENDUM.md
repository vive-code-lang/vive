# Diagnostic source-stage correction

The original helper incorrectly required source=None for all standalone errors.
Its exact bytes remain in original-blanket-source-none.py.txt; Root's first
focused failure log is copied verbatim to first-parser-source-failure.stderr.

load() labels parser-stage tokens with the logical filename source.vive. The
duplicate-field declaration and excluded field-assignment syntax are rejected
at that stage. Later standalone Checked diagnostics retain their existing None
filename. The corrected helper requires exactly source.vive for N03 and N05,
and exactly None for the remaining four refusals, with positive line/column
checks in both cases.

No Source, value/sentinel/guard/context oracle or selected diagnostic code changed.
This correction concerns diagnostic attribution only. No compiler implementation
was read or executed; the updated test AST parses. Root owns execution.
