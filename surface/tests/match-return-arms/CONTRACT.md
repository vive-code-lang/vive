# Candidate explicit return arms

The proposed Source statement form is `Tag(payload) => return expr;` or
`Tag(payload) => return;`, mixed with existing ordinary block arms. It only
removes braces around one existing return statement. `return;` means ordinary
trap/refusal, exactly as today; it is not unit success. Bare expression arms,
match expressions, assignments/other statements, comma terminators and implicit
function returns remain excluded. No Core/Frame grammar or ABI is selected.

This follows surface/PLAN.md's later expression-arm work and the scope/evaluation/
cleanup/origin obligations in docs/research/fable-second-review.md:98-101.
`=> expr;` would require choosing between implicit function return and a future
match-expression value; the explicit return avoids making that choice. An actual
match expression additionally needs expression typing/join/publication rules.

Current Surface/Syntax.lean:494-500 always calls block(depth+1) after `=>`.
At baseline source bd2cd011b0419812fc663e81db9b0e97e66cbd7a, maintained prebuilt
surfaceCompiler declared 7e9e admits control (exit0) and refuses candidate
(exit2, S_SYNTAX, `expected {, found return`, line12 column18). Raw baseline
receipts are retained separately under /tmp/vive-return-arm-packet-20261117.
The first receiver assertion abbreviated that message incorrectly and exited1;
a subsequent review checked those same receipts without rerunning targets.
No implementation, program runtime, native, model or compiler build ran here.

Minimal parser recipe: after the pattern arrow, use block(depth+1) unchanged
unless the next token is return. For that token, charge checkDepth(depth+1,32),
save/set Cursor.blockDepth, call the EXISTING statement(depth+1), restore parent
depth, and place that one statement in the existing arm Array Stmt. Do not call
statementFrom directly or synthesize return/tag locations. ORIGINS.json records
all three authored short-return sites. No new AST/lowering or implicit scope.

Existing Elaboration/Statements:123-134 nests payload scope and checks every arm;
Aggregate:142-166 evaluates the scrutinee once and scopes the selected arm.
Ownership/Lower:273-301 retains selected payload cleanup. Preserve those paths,
full diagnostics/origins and normal block fallthrough/cleanup. NEGATIVES.json
records strict exclusions and later depth/source-head obligations for Root tests.

The paired scalar source has one Result helper, three modes, a mixed ordinary
block arm, an explicit empty-return arm, and nine independent literal outcomes.
Selecting the value arm must not evaluate the other arm's dynamic division trap.
Trap outputs retain sentinel987654321. These pure observations do not independently
count temporal side effects. OWNING.json freezes
only three literal brace removals in the current #435 candidate, for later reuse
of its existing13 contexts/actor/full oracles as a separate syntax treatment.

COUNTS.json compares four realistic maintained sources against braces+return
only, without removing refinements, cleanup, provider text or factoring helpers.
Punctuation/byte counts are not provider tokens or a 2x/whole-agent claim. Root
owns implementation, tests/specs and later execution. Suggested future subject:
`test(surface): freeze explicit return match arms`.

## Bounded implementation

The parser now accepts only a block or one explicit return after an arm arrow.
The short form becomes the existing one-statement arm, with the same logical
scope/depth and authored return-token site. Existing return elaboration, range
checks, ownership transfer, cleanup and Core lowering remain unchanged. No
match expression, implicit return or arbitrary short statement is introduced.
Implementation qualification is pending; the original parser refusal is retained.

## Finite qualification

At `0999ace92` / tools `e6ffd9486`, the scalar receiver passes 24 commands,
36 Reference / 72 native observations over nine literal contexts. The separate
owning-composition pair passes 288 expected statuses, 52 Reference / 104 native
observations over the same 13 prior contexts, with the child-take topology and
unchanged complete native actor effects. Both call strategies and O0/O2 pass.
All sixteen owned native outputs were retired after their final consumers.
The corrected 37-method focused suite passes; the original constructor-diagnostic
expectation failure is preserved and a separate Bool/numeric type control passes.

Matched scalar sources cost 178/172 tokens on both tokenizers; owning composition
costs 403/397 cl100k and 402/396 o200k. These are source-only six-token savings,
not complete agent costs, a Core comparison or a minimum 2x result. See
[QUALIFIED.json](QUALIFIED.json). The full 2,835-test regression passes at `7b3c66b82` with actual exit 0;
[immutable evidence](../../../docs/research/results/explicit-return-arms-linux-20261117.json) is release/download/restore verified; native refinement and broader match expressions remain separate.
