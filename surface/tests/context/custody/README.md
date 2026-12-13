# One selected custody boundary

The [reader](reader.vive) owns `h` across a counted loop. In its first
iteration a scalar also called `h` is visible inside the branch. The
`continue` keeps the reader live. Outside the branch, `read_reader`
uses the original owner.

```sh
./dev build vive nativeC surfaceCompiler collectionCases
./vive inspect surface/tests/context/custody/reader.vive run line:25
./vive inspect surface/tests/context/custody/reader.vive relay line:47
python3 -m unittest surface.tests.component.test_custody_entries surface.tests.component.test_custody_smoke surface.tests.component.test_authored_sites surface.tests.component.test_authored_snapshot
```

For each checked instruction, `owners` lists physical slots and
`slots` gives their source names, types and required exit states.
`run` has to consume the reader. `relay` must retain its input on
both exits. The tests use the 11 [entry states](oracle.json), including
an owner-free nested loop. Static inspection alone does not establish
that a particular input reaches a statement. The four [execution
histories](native-smoke.json) compare Reference results with file
events, finalizations, exact handle identity and published output.

## Earlier authored custody study

The notes below describe the [draft collector](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/context/custody).

This frozen [source and oracle](oracle.json) precedes collector implementation.
It specifies one exact authored statement entry: live owner identities, the
function's return obligation and the nearest loop's continuing obligation.
An active owner-free loop differs from no loop. Same-name scalar shadows differ
from the live owner. A retained helper must return its input to its caller;
it does not own the caller's modeled-trap finalization authority.

The independent packet contains 11 accepted, six refused, eight stale, four
budget, one ambiguous-origin and five corruption scenarios. Its 53 source lines
and token spans were checked directly before implementation. These are proposed
expectations, not passing tool, Core or runtime observations. A consumed-close
arm entry does not denote a point before the implicit selected payload check.

The staged work is deliberately narrow:

1. Map authored function/Binding/statement ordinals and token spans to actual
   checked identities. Never use display names or Python object IDs externally.
2. Collect one entry during a complete final ordinary custody walk. Require
   normal type/custody admission; discard partial collection on failure. The
   private scope planner's prospective failure callback cannot certify facts.
3. Freeze a separate compiler/provider/profile/query-bound `custody_basis`,
   limits and the opt-in context envelope before publishing a public tool reply.
   Existing Source-only and provider-edit revisions keep their meanings.
4. Check actual edits through Core, Reference and native execution before
   accounting. Give Core equally focused source/SSA context and charge teaching,
   all replies, failures, repairs and provider/compiler binding work.

Generated scope expansion can reuse one authored origin for several states.
Refuse an ambiguous selection rather than choosing its first generated event.
Full-graph validation includes unused bodies. Keep acquisition refusal, retained
read errors, consumed close errors, error zero and helper duties distinct.
Unsupported pending/SSH/async and broader resource profiles remain explicit.

No CLI spelling, new syntax or production contract is frozen. The public
revision/budget/format/edit stages are not implemented by the internal collector.
Every future successful tool response must still say `core_admission: not-run`
unless a separately bound generated client artifact was actually admitted.
See the [active resource/context plan](../../../authoring/resources/scope-and-context.md).

The authored-site index is an internal prototype. Six Source-only test groups
check literal ordinals/spans, reordered checked containers, lexical shadows,
count preheaders, tree aliases and invalid selections normally and under
optimized Python. Its input must already have complete normal admission.
The tests use explicit synthetic Reader metadata; they run no Core query.

The selected collector adds twelve Source-only groups covering all 11 literal
entry states, normal-admission gates, prospective-callback exclusion, exact
shadow identity, budgets, a later custody failure and ambiguous marked origins.
These pass normally and under optimized Python alongside 37 existing resource
and scope groups. The earlier candidate passes 1,725 full Python tests. Independent review then
reproduced a stale in-memory index/model gap; new guards reject erased/retyped
formals and changed plans, terminals, domains or profiles before and after
collection. Authored mapping may ignore container order, but observation still
requires the normal parameter prefix. Marked units refuse the intended
`ambiguous-origin` reason before any source-name correspondence. Twelve collector
groups include these additive controls. Full regression at `a806eb032` passes
1,728 Python tests; the [compact receipt](../../../../docs/research/results/surface-custody-context/summary.json)
links both candidates and verified raw evidence. Public tooling remains gated.

Both language references were reviewed against VC-004, VC-018 and VC-019.
This internal observation work changes no grammar, admission permission,
custody semantics, ABI, public context response or revision definition. Core's
companion remains compatible; no contract revision or Core source lock changes.

The separate [four-history client smoke](native-smoke.json) freezes actual
Source→Core integration expectations before its receiver runs. It uses this same
source's explicit policy: zero trips still close; a same-name shadow/continue
leaves the real owner live; a read Err0 followed by close Err9 returns Err9; a
read-payload trap discards even a malformed trap-cleanup payload. Both emitters,
scripted Reference, physical native observations, exact grants and Result2
sentinels are separate from the internal facts checks. These informed histories
are not new blind holdouts or proof that a fact describes a runtime event.

The bounded receiver is `runtime_smoke.py`. Its 83 actors cover actual provider
and generated-client checks/snapshots, full/selected APIs, eight scripted
Reference observations, six exact grant denials, two typed C exports and 24
physical native observations across O0/O2/fatal ASan+UBSan. Six binaries retire
after their last consumers. Five pure receiver groups pass normally/-O.

Run from the exact producing checkout with its recorded Core tree and seven
built targets, using a fresh task directory:

```sh
.venv/bin/python surface/tests/context/custody/runtime_smoke.py \
  --source-revision "$(git rev-parse HEAD)" \
  --core-tools-built-from 540c6c0c66f4e9baa93104aa3425f636ea90939b \
  --build-report .local/object-model-research/core-integration-private-groups/report.json \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake --cc /usr/sbin/clang \
  --artifacts .local/object-model-research/custody-client-smoke-01
```

The build receipt and guarded tools are recorded separately. This is not the
future cryptographic query/build correspondence seal, public facts endpoint,
edit qualification, native theorem or efficiency measurement. The introducing checkpoint was unrun. Actual Source `0b3fd1b74` / Core
`540c6c0c6` now passes all 83 actors and retires all six binaries; the
[integration receipt](../../../../docs/research/results/surface-custody-context/integration-summary.json)
preserves exact pins, the startup-guard refusal and verified raw evidence.
