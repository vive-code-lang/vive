# Source qualification correction

The original statement that all eight module Source tests passed normal/-O was
incorrect. The reviewed logs retained in `mutable-byte-module-effects` contain
one failure and one error. A combined shell command returned the status of its
final diff check, masking the unittest failure; Root repeated that summary
without inspecting those logs. The original logs and immutable release asset
remain unchanged.

The first receiver incorrectly expected False from the unchanged no-count helper.
After correcting that expectation to None, it still invoked count preflight for
original-module authority mutations. That helper intentionally does no admission
work without a loop. The test must invoke the actual byte preflight with current
parsed triples and mutated groups. A failed subtest also escaped its scope before
reading `caught.exception`; the corrected receiver keeps that inspection inside
the subtest. No production compiler, source/API or behavior oracle changed.

A separate corrected original-scope receiver preserves all twelve original
refusals, including N10 static forwarding. It was run against all 46 compiler
source files from exact Git revision `24a31f2b7`; both normal and optimized Python
processes exited 0 and passed eight methods. Its only relocation adaptation sets
the repository ROOT explicitly. This is a new Source-only replay, not a relabeling
of the original failed receipt or a new Core/native run.

The maintained current receiver separately adopts N10 under the later static
forwarding feature. That wider scope is not substituted into the original replay.
The original 24 Reference / 48 native behavior observations, four native empty
checks and four tool histories / 14 CLI calls were independently passed and
remain unchanged. The earlier immutable asset already preserves its failed
Source logs; supplemental correction receipts are retained with the
[forwarding checkpoint](../mutable-byte-forwarding/EVIDENCE.md). Always inspect actual process exit codes and the saved test summary.
