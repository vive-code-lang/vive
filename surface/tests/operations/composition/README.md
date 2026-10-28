# Use the backing while the late duty remains live

This directory preserves the independent Core controls and experiments that led
to D54's bounded [public operation continuations](ADMISSION.md). The public path
is qualified at `54450d13`: 85 source/tool receipts, six Reference/48 native
observations and three admitted wrong-policy controls (18/18). Earlier records
below retain their original admission scope and source/tool pins.

## Independent Core control

This original control is hand-authored Core; running it alone does not exercise
the public Surface body path. Use `public_check.py` and `--body-surface` for that.

The client calls `target_first`. Success consumes the pending read and receipt,
then exchanges the backing word with 777, releases the backing, and returns the
old word plus the separate LateAck duty. Refusal spends the receipt and returns
the same Read<Both>. Both exits retain the exact incoming view. The exchange has
an explicit refusal continuation which still releases backing and retains LateAck;
this is a policy choice, not a proof that every backing has an element.

The test driver supplies the private issuer and receipts, retries target refusal,
and settles/recycles after the client returns. It must no longer inspect or drop
the backing: that work has moved into the independently authored client. The
existing split oracle and allocation observer remain byte-for-byte unchanged.
The expected first word stays zero, the observed freed word is 777, and stale
receipt/generation-exhaustion behavior remains identical. This is still a scripted
receiver, not a real I/O adapter or complete Surface lifecycle implementation.

The source neighbors reject abandoned LateAck, receipt reuse, wrong phases,
backing use after release and faults before or after release. Checked storage
returns require this local buffer to be vacant: removing `drop data` rejects at
`return ok`. This corrects the earlier assertion that ordinary returns implicitly
dispose of that backing. Fault disposal is a separate policy; LateAck still has
no implicit disposer.

Run the source neighbors with `../source/check.py --corpus` pointing to
`rejections.json`. Run the existing receiver with its distinct composition mode:

```sh
.venv/bin/python surface/tests/operations/split/control.py --composition \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-operation-composition
```

The required six Reference/48 native observations and three admitted policy
mutants remain unchanged. Reports identify this as a hand-Core body control;
neither the whole-operation Surface alias nor a prospective owning body is
compiled by this mode. Freeze a clean source revision and build the matching
Core tools before retaining qualification evidence.

Frozen source/tools `6f00d9be` pass all eleven source pairs and the complete
runtime receiver. The [source record](../../../../docs/spec/results/surface-operation-composition-source.json)
keeps all 22 commands and source-located refusals. The
[runtime record](../../../../docs/spec/results/surface-operation-composition-runtime.json)
keeps every observation, including real allocation denial and three admitted
wrong policies. `evidence.py` checks the source receipts; the shared runtime
validator requires `composition=True` and rejects a Surface-admission claim.
The earlier dirty preflight remains separate from these committed-source runs.

## Before choosing source syntax

`plan-cases.json` freezes a syntax-independent next step before implementation:
one selected checked operation, local word literals, a separate action list on
each ordinary exit, explicit exchange-refusal policy and complete returned roles.
Its twenty negative neighbors reject lost duties, unavailable roles, implicit
refusal policy and invalid words. This is internal plan notation, not Surface
grammar. An observed Core word has no inferred bounded Surface domain; applying
a fallible domain guard while LateAck remains live still needs a custody rule.

The internal `operation_branches` implementation derives a private contract from
the checked provider and these action lists. It retains the root, requires every
remaining role on return, and emits explicit Core continuations for both exchange
outcomes. Only local word initialization, word-buffer exchange and word/buffer
disposal are admitted; opaque duties cannot use that disposal path. The caller
must still run ordinary Core admission. `control.py --composition-plan` queries
the real public provider and runs the generated plan through the same receiver.
This internal route neither parses an owning Surface body nor establishes a new
public result representation. Clean-source qualification is recorded separately
from development preflights.

Frozen internal source/tools `b491b6cd` pass the public query and the same
six Reference/48 native observations with three admitted policy controls (18/18).
The [generated-plan record](../../../../docs/spec/results/surface-operation-branch-plan.json)
is separate from the hand-Core control. Its validator requires the public query,
complete provider refusal roles and the explicit internal-plan profile. A passing
plan run does not establish owning Surface source admission.

Compare S0's named-product match with inferred role bindings against this same
boundary. The result can flatten to private slots without creating a storable
anchored product. Preserve every branch role in authoring context and source maps.

A larger client that also attempts `late_ack` has three distinct live sets:
settled success, original Read<Both> on target refusal, or LateAck on late refusal.
Those cannot share one ordinary Core refusal exit by erasing the difference or
returning a scalar tag beside lost duties. Compare checked continuation lowering
and an explicit multi-alternative transport before widening that profile. This
control deliberately keeps two expressible exits and leaves settlement outside.

No token-efficiency, binary-size or performance result follows from this control.
Provider-query/context, adapters, branch bodies and repair costs remain charged
when complete clients are compared. The stopped paid authoring cohort stays stopped.

## Raw-word boundary holdouts

`words.json` freezes four independent values at the unsigned 32-bit limit,
immediately above it, above the signed 64-bit limit and at the unsigned 64-bit
limit. `word_holdouts.py` specializes the internal plan with each value and uses
the same driver and unchanged allocation observer. It checks Reference execution
and Clang O0/O2/fatal sanitizers with allocation allowed and denied. It requires
committed source and records source state before and after execution.

```sh
python3 surface/tests/operations/composition/word_holdouts.py \
  --artifacts .local/branch-word-run --lake /path/to/core/lake \
  --core-tools-built-from ACTUAL_BUILD_REVISION
```

These are internal Core-word holdouts, not an extension of Surface's admitted
numeric domains. The [source-form comparison](SOURCE.md) keeps checked conversion
and live late-acknowledgement duties explicit before any body syntax is admitted.

Frozen source/tools `7b13253c` pass all four Reference and 24 native observations.
The [word record](../../../../docs/spec/results/surface-operation-branch-words.json)
retains every command and the unchanged source state. Its independent validator
rejects high-bit truncation, signed reinterpretation, missing allocation refusal,
wrong freed contents and weakened sanitizer flags even when the corresponding
summary and command output are changed together.

## Closed selected-role plans

`operation_roles.replace_role` expands the separately frozen `role-cases.json`
into the complete branch plan. The selected output-only buffer is the body's
only resource; all provider names are reserved against local shadowing. The body
must consume that buffer and return its local replacement words. Other roles and
the other exit are forwarded by identity, and remain present in the derived
contract. This bounded profile has no captures, callbacks or general row types.

`../split/control.py --role-plan` qualifies this distinct internal route through
the same public query and independent receiver. It still requires ordinary Core
admission and does not parse an owning Surface body. The twenty selected-role
negative neighbors supplement the earlier complete-branch corpus; they do not
replace it. The positive expansion emits the same Core as the explicit plan.

Source/tools `9875af7e` pass the separate 6 Reference/48 native receiver and
18/18 admitted-policy observations. The [retained role record](../../../../docs/spec/results/surface-operation-role-plan.json)
stores the source/profile delta because every actual command receipt and
observation equals the earlier explicit-plan run after path normalization.
This finite case has one returned word and one duty; it does not qualify the
multi-word return-order boundary raised by the subsequent design review.

## Positional return-order regression

`ordering.json` and `ordering-forward.vive.inc` fix a positional receiver that
expects two words to encode as 1020. The pre-fix reversed return list passed Core
admission but produced 2010 in Reference execution. The repair at `eeec0f6f`
makes all three return-list permutations emit the same unit and pass three
Reference/18 native observations with unchanged allocation expectations. Run
`word_holdouts.py --ordering` to exercise this separate profile. The
[ordering record](../../../../docs/spec/results/surface-operation-branch-ordering.json)
retains the actual pre-fix admission/observation and every repaired receipt.

Return lists express live-role membership. Formal order is incoming provider
order, body-local outputs by first initialization, then remaining provider outputs
in provider order. This preserves the earlier single-word layout and does not
freeze a public owning ABI. Wrong-order value mutations remain rejected even if
the report and command output are altered together.

Internal failures carry `BranchPlanError.edge` and zero-based `action_index` for
the future source mapper. Missing and unavailable return roles are named, and
malformed exchange/drop role names reject without escaping as Python `TypeError`.
This is internal diagnostic coverage; no owning-body source location is claimed.

## Experimental explicit-body source

`operation_bodies.probe` parses the separately frozen `body-source.json` cases
outside the public module loader. Five positives and 26 source-located refusals
cover explicit bodies, identity-forwarded exits and the existing numeric bound.
The three equivalent spellings emit identical Core to the explicit plan.
`BodyProbe.emit` maps explicit actions to their source locations and generated
identity forwarding to the declaration; `contract` exposes every exit role and
marks returned words as private Core words without Surface numeric operations.

`../split/control.py --body-probe` queries each actual provider and recompiles
the candidate for the baseline and all admitted policy mutants before ordinary
Core admission and the unchanged runtime receiver. This experimental parser path
does not make the candidate valid through `surface/vive`: the public loader still
rejects its body syntax. Source admission requires the next paired-spec review.

Frozen source/tools `4f4cb2ab` qualify this probe with all five actual Core
admissions, 26 source-located rejections, 6 Reference/48 native observations and
three admitted policy mutants (18/18). The [probe record](../../../../docs/spec/results/surface-operation-body-probe.json)
keeps each public provider query, complete derived contracts and source maps,
plus the actual public-CLI refusal. Its validator rejects erased context duties,
invented numeric domains and changed rejection locations. Development preflights
remain separate; the first preflight had an output-relative import-path error
in the runner, repaired without changing any oracle.

## Shorter independent Core control

`compact.vive` uses `else done`, an ordinary private name and the same explicit
buffer release. Its separate forwarder adapts that name only. Source/tools
`779c7fc3` pass the [missing-release source pair](../../../../docs/spec/results/surface-operation-composition-cleanup.json)
and [complete runtime receiver](../../../../docs/spec/results/surface-operation-composition-compact.json)
(6/48 plus 18/18), matching the experimental body observations. Use
`../split/control.py --composition-compact` for this mode. No fixture was weakened
to shorten the Core source.

## Direct-continuation alternative

`probe(..., syntax='continuation')` parses `continuation-source.json` with the same
action checker and emitter. The body after the selected call handles success;
`else` handles refusal. Omitted bodies forward the complete exit by identity,
while written empty bodies reject. The declaration ends at its closing brace.
All five sources have the same complete contracts, actions and emitted Core as
their explicit-body controls; separate parses keep distinct lexical view objects.
The same 26 source refusals retain their own frozen locations.

Run `../split/control.py --body-probe --body-syntax continuation` for the separate
public-query/Core/reference/native receiver. Its metadata identifies the source
form, and source maps follow the shorter source's actual lines. At this historical
pin both forms remained outside the public loader. D54 later admits direct
continuations through a separately qualified public path.

Frozen source/tools `b2a8c640` pass all five Core admissions, 26 source refusals,
6 Reference/48 native observations and the three admitted policies (18/18).
The [continuation record](../../../../docs/spec/results/surface-operation-continuation-probe.json)
retains its own public queries, context, source maps and actual public-CLI refusal;
it cannot be validated as the earlier explicit-source profile. The full suite
passed 417 tests before its additional evidence test was added and checked.
