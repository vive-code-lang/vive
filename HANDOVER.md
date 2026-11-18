# Vive recovery checkpoint

Continue autonomously on shared main. Root Shahzad/Codex owns HEAD/index.
No active build or target qualification hold. Helpers use scratch-only patches.
Read `.local/LOCAL_AGENTS.md` for private transport and process details.

## Current feature

Explicit returned-match statements are implemented at748d3543e, with the Lean
metadata-layout correction atb87ba9fbe. `return match value { Tag(x) => expr; ... };`
normalizes to existing match/return nodes. Every derived return keeps its own
actual arrow site; outer marker/match and expression origins remain. Existing
scope/depth/type/effect/custody checks apply. No general Expr.match, new Core IR,
ABI or owning profile follows. Read[qualification](surface/tests/returned-match/QUALIFIED.md) and[design](surface/design/returned-match.md).

Packetb513 precedes implementation. Seven old-tool baseline commands meet their
forecasts. First748d build exits1/8.568309s; correctedb87 all-five build passes0/
163.294033s. Atb87,65focused methods pass0/1.960s, including six new methods and
actual emitted Core in both call modes. Runtime3672021ab/toolb87 passes76commands0,
24Reference/48native observations over six histories and four cells. Eight ELF
outputs retire131072allocatedbytes and every path is absent. Source-site/AST
checks establish no temporal effect counter or new owning-return qualification.

D277/C289 generated/static checks pass0/887reviewed paths/16grammar examples.
The Source-only119/120-token comparison is a one-token change with byte-identical
emitted C per mode, not a direct-Core or whole-agent gain. Verified evidence371
metadata is integrated, with original failed/fixed builds and exact runtime pins.

## Earlier checkpoint and open gate

Public numeric Source schemes (#458) and evidence370 are published at5af0ac092.
Every demanded nominal body checks; uninstantiated public schemes retain explicit
deferred typing/preflight, separate API/context and concrete native entry limits.
The companion guide retains75focused/216runtime/2Sourceeditor observations.

The broad fulla1a8/tools c702 is INCOMPLETE at1200second supervisor exit1. Normal
test-completion exit and final failure traceback are unavailable. The inferred
IO-method replay passes unchanged0/1.476s; it does not establish the original
cause or repair the full. Follow[#459](https://github.com/vive-code-lang/vive/issues/459).
Earlier2917full remains757f1c83f/tools45a7. No blind full rerun for each syntax
slice. No owned Cargo output exists; retain Lean2.7GiB for continued work.

## Next

Publish D277 and close bounded#460 with exact limits. Incoming88cc1c5e6
Vorbis/FFmpeg work and363f floating transport are preserved at merge2f52782fd;
the affected local ambient integration exits0/3.151300s with compiledb87.
That smoke receipt remains local pending the next combined evidence checkpoint. Preserve
published history and mandatory push/readback. Continue features autonomously;
value-producing match/join feasibility is being inspected in scratch only, with
no implementation or selected default. Never introduce a fake zero initializer
for a domain that excludes zero. General resource/concurrency/deployment and
minimum2x whole-agent gates remain open. No active FFmpeg/performance work here.
