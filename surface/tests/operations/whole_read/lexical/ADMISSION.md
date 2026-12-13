# Lexical operation admission

This record describes the pre-1.0 source experiments. See the [typed client and replay](README.md) for current instructions.

Status: D60/C59 normal CLI admission is implemented and qualified. At matching
source/tools `bb7619c0`, both spellings pass 54 public-tool/Core receipts; each
passes 320 Reference and 960 native observations. Nine actual provider edits add
280/840 observations and two required source refusals. Fresh `462e9907` tools,
after Core's word-bound/demand and collection release, preserve all observations,
all four legacy receiver suites and 23 generated C files byte for byte.

[Public tools](../../../../../docs/spec/results/lexical-public/tools.json) ·
[Runtime/provider receipts](../../../../../docs/spec/results/lexical-public/runtime.json) ·
[Incoming Core reconciliation](../../../../../docs/spec/results/lexical-public/reconciled.json)

These are finite scripted-provider results. Private visibility, no physical I/O
adapter, the provider-freshness limit and the open whole-agent cost gate remain.
Earlier isolated and gated-module receipts retain their own source/tool revisions.

## Admitted boundary

Admit one private operation declaration in one standalone Surface module,
attached to one freshly checked Core provider. The explicit header declares only
additional caller-held roles with `name:operation.formal(root)`. It selects an
existing checked incoming type and exact root; it performs no call and mints no
resource. Initial word roles remain fully bound unsigned literals within the
existing Surface bound. Unanchored additional inputs and a second root stay out.

The terminal `return handler()` calls that static handler and forwards both
ordinary outcomes with every remaining duty. Full `return ok(...)` and
`return err(...)` remain explicit controls. All exits for one outer outcome must
have the same complete slots, phases and occupancy. This rule is separate from
existing nested declarations' initial-outcome returns; do not reinterpret old
source. No hidden sum, callback, closure, cleanup, wait or cancellation is added.

Private units remain unavailable as public API, host exports, scalar calls or
imported operation units. Reject additional functions, local types and imports,
including an explicit import aliased `core`. Keep checked provider visibility,
word-result ordering, name collisions, exact anchors, source snapshots and
bounded expansion. Existing private issuers are never selectable from a public
query. Stale emitted Core is not repaired or certified by a fresh context reply.

## Parser integration history

Use one provider-independent parse over the actual module token stream. Add an
internal `experimental_lexical` gate, default false and absent from the public
CLI. Select the lexical declaration only when its balanced outer header closes
immediately before `=`. Ordinary scalar `f(x:Domain)->Result` and existing
`f=core.operation(...)` declarations keep their current parsers. Do not implement
exception-based fallback or inspect a provider to choose grammar.

Factor the existing isolated parser into a declaration parser taking the
current token stream; its standalone wrapper continues to require one module
and one declaration. Preserve source tokens and declaration start/end for every
context format. Represent the lexical declaration explicitly on the parsed
function; do not disguise it as a legacy forwarding body or drop the header.
Graph discovery must recognize it in dependency modules before checking private
import restrictions. The checked wrapper reuses the already qualified elaborator
and emitter, with an identifiable experimental profile.

The context reader currently assumes every operation body uses `fn.forwarding`.
Handle lexical spans explicitly, preserving complete resolved calls and source
locations. Public API and scalar/host emission must still refuse the private
entry. Source/edit tools must not infer an ordinary editable scalar body from
this new declaration. Recheck captured source bytes after provider-dependent
elaboration; a changed entry cannot be returned as checked.

## Qualification gates

1. Freeze module scope, declaration dispatch, visibility, snapshot and source
   context cases. Keep the two existing source controls, seventeen source
   refusals, actual provider edits and direct/native oracles unchanged.
2. Exercise the opt-in normal module graph, actual context formats and unit
   emission. Compare exact Core and maps to the qualified source parser, then
   run the independent Reference/native receivers through this new route.
3. Keep the default loader and real CLI rejecting these sources until deliberate
   shared-spec review. Legacy scalar, forwarding, flat and nested diagnostics
   must retain their supported behavior and admission. Preserve source budgets,
   depth 32, authored/expanded action bounds 256 and frame-slot bounds 256.
4. After explicit shared-path handback, update both references and affected
   compatibility contracts, then qualify the actual default CLI with no probe
   fallback. Review fresh provider edits, private issuers, exact result ordering,
   source staleness, same-type wrong values and handler refusal-retained duties.

Core's new `core/bench/map-residents/` experiments are relevant future input for
checked iteration over several cells. They preserve generative backing/visit
identity and mandatory value returns, but remain a separate experimental source
checker/lowering. They grant no multi-root, escaping-view or concurrent map
admission to this one-root Surface slice. Ordinary runtime calls and published
map benchmarks are not a general proof of native refinement.

## Cost and next scope

The direct selector is 72 versus 191 Core tokens on this one fixture. Complete
source plus equally encoded declarations saves only about 4.6%, and optional full
binding retrieval adds cost. Do not freeze the language or declare a whole-agent
gate from local syntax savings. Module integration makes the checked feature
usable; broader handler composition and independent authoring tasks remain needed.

The original default-off module gate is now an explicit research label only.
Ordinary module parsing recognizes the new header without a flag. The default
contract is `private-lexical-operation-continuation`; the isolated probe still
reports its research identity. Review disposition is in [modules/REVIEW.md](modules/REVIEW.md).
The reviewed module/provider replay at `4e182634` retains both 320/960 matrices,
280/840 provider-edit observations and two required source refusals. Those
internal runs do not substitute for the normal public-tool gate.

## Reproduce the public gate

Run from the repository root after building the matching committed Core tools.
Use a fresh ignored artifact directory for every command.

```sh
.venv/bin/python surface/tests/operations/whole_read/lexical/modules/public_check.py \
  --artifacts .local/lexical-tools --lake /path/to/lake --core-tools-built-from HEAD
.venv/bin/python surface/tests/operations/whole_read/lexical/check.py \
  --source selector --direct-entry --public-source \
  --artifacts .local/lexical-native --lake /path/to/lake --core-tools-built-from HEAD
.venv/bin/python surface/tests/operations/whole_read/lexical/source/edits/check.py \
  --public-source --artifacts .local/lexical-edits \
  --lake /path/to/lake --core-tools-built-from HEAD
```

Repeat the native command with `--source explicit-exits`. The public receivers
invoke normal CLI check/context/emission and never fall back to the isolated
probe. Original default-closed receivers require their historical source revision;
`--closed` is a pre-admission control, not a current acceptance test.
