# Explicit returned match statements

`return match value { Tag(payload) => expr; ... };` shares one explicit return
marker. Each arm and the complete statement require a semicolon. The parser
normalizes this form to existing match/return nodes. Bindings, nested expression
matches, arbitrary arm blocks, comma arms and implicit returns stay excluded;
ordinary block and explicit-return matches remain available.

Each normalized return uses its distinct authored arrow site. The outer return
head, actual match token, payload names and expression sites keep their origins.
Logical arm scope/depth and ordinary type, effect, exhaustive-match, custody,
trap and publication checks remain. This adds no Core operation or owning profile.

The independent six-file packet was frozen at `b5137e231`. Seven baseline commands
with tools `c702` meet their forecasts: candidate exit 2 / S_SYNTAX, control/API exit 0 and
actual emitted Core inline/shared exit 0. The implementation at `748d3543e` first fails
the all-five build with exit 1 / 8.568309 seconds on Lean record-layout syntax. The formatting
fix at `b87ba9fbe` builds all five tools with exit 0 / 163.294033 seconds. At that same source
and tools, 65 focused methods pass with exit 0 in 1.960 unittest / 2.126868 supervised seconds, including
six new methods, exact API and actual Core admission in both lowering modes,
twelve frozen refusals, normalized AST/site checks and existing scope/spawn budgets.

At `3672021ab` / tools `b87`, the runtime receiver passes 76 commands, all exit 0:
two Source checks, two API queries, four Core/native cells and 48 native calls.
Six literal histories repeat across candidate/control, inline/shared and O0/O2,
producing 24 Reference observations (16 true / 8 false) and 48 native (32 true / 16 false).
Unselected division/underflow arms do not trap. Selected traps refuse without
publication; successful `Err(0)` handling returns 10. Actual two-input/one-output C
prototypes, full result words, frozen 987654321 sentinel and two canaries pass.
The observer reuses the earlier arithmetic host with one explicit sentinel
adaptation; it is not a new independent observer.

Eight owned executable ELFs retire 125,696 logical / 131,072 allocated bytes and every
reported path is absent. Repeated modes are observations of six histories, not
additional independent cases. One scrutinee AST occurrence is structural evidence;
there is no temporal effect or native helper-entry counter. This finite scalar
cohort adds no owning-return qualification, native theorem, speed, size or
whole-agent token claim. The earlier incomplete full regression remains open
under[#459](https://github.com/vive-code-lang/vive/issues/459); no new full was run
for this small syntax slice.

The [Source comparison](SOURCE-COST.json) counts 119 candidate / 120 control tokens
with both cl100k_base and o200k_base under tiktoken0.12.0. This one-token saving is
small and is not a direct-Core or whole-agent efficiency result. Retained emitted
C is byte-identical within each call mode (1,691 inline / 1,973 shared bytes).
This fixture gives no execution-speed or binary-size improvement from the syntax.

The [retained result](../../../docs/research/results/returned-match-linux-20261117.json)
links verified private evidence group371 and exact restoration instructions.
Upload, fresh download, every member, isolated restore and optimized saved-reader
checks exit 0. These are saved-evidence inspections, not new target execution.
The small Source-token comparison is a separate compact Git finding.
