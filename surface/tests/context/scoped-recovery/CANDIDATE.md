# Intended Source bodies — informed authoring record

The manual contract and 13 literal histories were sealed first; the manual subset
is now frozen at f9191c883, with three separately reviewed additions before execution.
TASK.md, CORE-CONTROL.md and these candidates were authored afterward, with no
compiler/parser/index/lowering/query/Core/native feedback. The candidates are
positive intentions only; at authoring, normal whole-source admission was unrun and could expose
a current profile limit. No failed prerequisite may be counted as an origin or
runtime control, and no expected history may be changed to follow a candidate.

worker.body changes the original mismatch fallback: for work_code == 0 it explicitly
matches one consuming close before returning Ok(0)/Err(c); the nonzero branch still
returns Err(work_code) with a live owner for the existing keep cleanup. A consumed
close's own payload trap has no owner to clean again. The normal success tail,
using keep and sibling bodies remain unchanged. This uses current syntax rather
than new recovery sugar. Exact admission, later ordinal/visibility maps and
normal-tool editing of the selected mixed worker remain separate gates.

shadow.body applies the same policy to code while retaining the original nested
h:Code/seen block and its lexical boundary. The recovery refusal path returns
before that later success-path shadow; ordinary success exits that block before
closing the actual outer Reader.

Three complete candidates are literal single-body splices into exact seed bytes:
candidate-main.vive, candidate-wrapper9.vive and candidate-shadow.vive. The second
keeps the historical wrapper's Ok(9); it is not the canonical task. The named original sources in
../scope-origins/ preserve the independent starting bytes. candidate-inventory.json records
mechanical byte identities only. Each .body has one transport LF after its closing
brace; remove exactly that LF when using the literal braced replacement, as the
mechanical splice did. A future CLI transaction must be real and separately
revision-checked; these copies are not successful edits or runtime results.
