# Reply-local factoring of selected custody facts

2026-11-06 — Shahzad/Codex-CustodyFormatOracle. Independent source/data proposal
before an encoder design. No imports, tests, executions, queries or builds. Root
integrates; future authored commits remain Conventional Commits. No public CLI,
basis, edit authority, language semantics or dependency admission change.

Propose one bounded candidate: retain one full function identity and a reply-local
Binding glossary; replace repeated records with small references. All current
selected-entry records belong to one function. If that condition or the exact
known facts shape fails, emit the original expanded facts instead of dropping data.
Keep the entire outer reply, dependency descriptor, installation/runtime data,
query statuses and limitations unchanged. This candidate does not move dependencies
to a receipt or pretend they disappear from the task.

`examples.json` independently supplies compact input and complete expanded expected
JSON for A04, A09, A11 and A01. Values come from the original53-line/eleven-state
oracle, not compiler output. `/oracle/source.vive` is one explicit path stand-in;
replace it identically with the real canonical path in both representations.
These four examples do not qualify the other seven states or any encoder.

## Small format and exact expansion

Envelope is exactly `{format:"custody-facts-local/0", f, b, v}`:

* `f = [file, function_ordinal, function_name_span, function_name]`.
* Each `b[i] = [binding_ordinal, name_span, name, type, mode]`. Table order is
  exactly the original `facts.bindings` order. Local `i` is unrelated to the
  authored Binding ordinal. It is scoped to this reply, never a persistent ID.
* A site is `[statement_ordinal, head_span, kind]`. It uses full `f` when expanded.
* `v` contains every original facts field except `bindings`. Sites use the above
  rows; `live`, `function_return_requires` and `loop.entry_requires` contain local
  Binding indexes. `trap_duty` rows are `[binding_index, action, authority]`.
  `name_resolution` preserves its display-name keys but maps them to indexes.
* Other values remain verbatim: status, return_contract, every domain/bound,
  core_admission and full boundary text. No implicit omission/default compression.
  `loop=null` is distinct from an object whose `entry_requires=[]`.

Precise decoder, as a specification rather than implementation:

1. Require the version, exact shapes and bounded tables. Reference indexes are
   exact nonnegative JSON integers below `len(b)`; booleans are not integers.
   Refuse malformed/dangling/conflicting glossary records, not guessed repairs.
2. Construct `F={file:f[0],ordinal:f[1],name_span:f[2],name:f[3]}`. For each row,
   construct `B[i]={function:F,ordinal:row[0],name_span:row[1],name:row[2],
   type:row[3],mode:row[4]}`. Construct site `S(t)={function:F,ordinal:t[0],
   head_span:t[1],kind:t[2]}`. Copy nested data freshly at each occurrence.
3. Copy `v`; expand its selected site, each Binding reference, each trap row and
   name-resolution value. Preserve list order and exact values. For a non-null
   loop, expand its site/requirements and keep its explicit kind. Do not infer
   loop presence or authority from empty lists, names, type strings or role.
4. Add `bindings=[B[0],...,B[n-1]]`. This yields the entire original semantic JSON
   facts object. No filesystem reads, checker calls or admission inference occur.

Losslessness means exact JSON values/types/array order, modulo object-key order;
incidental Python dictionary sharing is not semantic identity. Every authored
function/Binding/site identity field and mode survives. The encoder must check
that every full reference matches the chosen function/table entry exactly; same
spelling is insufficient. Unknown facts/record fields require expanded fallback,
not selective omission. A malformed compact message cannot manufacture a fallback
without the original full facts. Keep ordinary failures in their original form.

For A04 the glossary holds both `h:Reader` at Binding2/span16:8–9 and `h:Code` at
Binding5/span20:11–12. `live=[0]`, `name_resolution={h:1}` and loop requirements `[0]`
cannot collapse them. A09 retains the active while site with empty requirements;
no Count domain is invented merely because an outer for exists. A11 keeps mode
`edit`, caller-return obligation and explicit `retain-to-caller/retained-input`;
no close authority is inferred. A01 keeps owner-free acquire-error return, complete
Result/domain contracts and no-loop; it is not a runtime Err0/reachability claim.

## Qualification and honest cost accounting

Before any claim, decode each manual example to its independently supplied full
expectation; then cover all eleven literals using the existing independent full
receiver. Round-trip alone is insufficient: matching encoder/decoder mistakes can
round-trip. The JSON packet distinguishes valid-shaped semantic corruption (the
oracle must detect it) from malformed references (decoder must refuse). Test both
Python modes with explicit failures. Preserve old expanded corpus and failed runs.

Compare against the existing complete canonical expanded reply, including unchanged
dependencies and failure replies. Record separately: format/schema bytes and first
teaching/repair cost; recurring glossary/facts cost; full dependency/receipt cost;
any later retrieval, verification, cache-miss and failed-retrieval cost; decoder
work and failed-task/repair costs. This first candidate has no receipt retrieval.
Do not charge a shared glossary once when each independent task must learn it again.
An explicit expanded fallback may be preferable for A01 or other small records;
selecting it needs measured complete-reply costs, not an assumed win.

No size/token timings were measured here. Factoring is a hypothesis, not 2× whole-
agent success/cost evidence, a native guarantee or a unique optimum. Separate
function-only, function+Binding and expanded controls can be compared later without
changing the semantics, dependency basis or public defaults. Released to Root.

## Root's bounded implementation contract

Freeze these additional choices before writing the encoder. An explicit expanded
envelope is `{format:"custody-facts-expanded/0", v:original_facts}`. Unknown fields,
mixed-function records and otherwise unrepresentable valid facts use that form;
they are not silently erased. Malformed compact inputs are refused without
fallback guessing. This is a JSON presentation transform, not fact admission.

The input profile uses exact JSON dictionaries, lists, strings, integers, booleans
and null. Reject cycles, non-JSON Python values, fractional numbers, more than
8,192 values, nesting beyond 32, or complete canonical UTF-8 beyond 16 KiB. Bound
integer encoding work to 4,096 bits and the Binding table to the collector's 32
entries. These are prototype codec budgets, not source numeric types. Failure
produces no partial transformed value. Known references/spans use exact integers;
booleans never alias zero/one. Expanded fallback still obeys the input budget.
Input and returned representations are budgeted separately. An otherwise valid
full value near a byte/depth ceiling may be refused when its wrapper crosses the
output ceiling; that refusal is explicit and produces no partial representation.

Provide explicit compact and expanded forms plus an optional shorter-UTF-8 choice.
That choice compares complete envelopes, not just glossary content; it is a wire
heuristic and supplies no token or agent-comprehension result. Deeply copy nested
records so later caller mutations cannot change a returned representation.

Keep this helper disconnected from public CLI, captured worker approval and edit
revisions. Before integration, all eleven original semantic literals and complete
outer replies need their own gates. Dependency omission is never a permitted
format optimization. Preserve original independent four-pair expectations and
controls; add informed coverage separately instead of relabeling it as a holdout.

The first helper is `surface/tools/custody_format.py`. Its `encode`/`decode`
functions operate only on bounded JSON facts. It is disconnected from public
context, captured workers and edits. Component checks compare the four manual
pairs independently in both directions and distinguish malformed references from
structurally valid semantic corruption. Codec success is no type admission.

For later size diagnostics, use the original **unwrapped** complete expanded reply
as the strongest baseline. The new expanded envelope has its own framing cost;
it must not inflate that control. Auto mode compares only its two explicit codec
envelopes. Whole-reply dependency preservation, all eleven original semantic
states and agent behavior/cost remain separate qualification steps.

`qualify.py` supplies the next offline gate over one explicit retained `eff28`
45-reply cohort. It compares all 22 positives against the original eleven
semantic literals, verifies the copied historical Source/provider inputs, keeps
23 failures unchanged, and round-trips complete replies with unchanged outer
dependencies and runtime data. Five valid-shaped semantic/whole-reply corruption
controls remain separate from the seven codec test methods. It executes no
Source checker, provider query or client program.

The driver compiles exact committed formatter/helper bytes, avoids project pyc
selection, and uses pinned cached tiktoken encodings without network fallback.
Complete-reply byte/token counts are diagnostic on historical debug envelopes,
with the original unwrapped reply as baseline. They establish no production or
whole-agent gain. Use separate normal/optimized inputs and fresh output paths.

For downloaded study inputs, add `--from-study` and point `--evidence` at the
restored normal or optimized study directory. The driver rechecks its preserved
original inputs and recomputes the pure format outputs; it executes no historical
captured worker. Record the actual replaying source revision separately.
