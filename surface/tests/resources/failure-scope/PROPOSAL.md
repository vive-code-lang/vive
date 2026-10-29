# Failure scopes: remove repetition, keep the choice

This is a bounded **experiment proposal**, not admitted Surface syntax. The
normal parser must continue rejecting the candidate. The
[31-history manual baseline](../stored-choice/lossless/README.md) now has actual
native and scripted Core Reference evidence. Those expectations stay unchanged.

## Candidate spelling

```vive
using replace first := make_choice(a,x,3);
using replace second := make_choice(b,y,4);
right := take_choice(second)?;
left := take_choice(first)?;
return Ok(Total(left)*257+Total(right));
```

`using POLICY name := ACQUISITION;` selects an owner-free acquisition refusal
and failure cleanup for the new owner. It unwraps `Ok(owner)` and propagates an
ordinary `Err(code)` after settling eligible earlier marked owners. The marker
already selects this operation; a second postfix `?` on the acquisition is not
part of the candidate. The policy is mandatory: `keep` preserves the carried
error, while `replace` chooses the error from a failing finalizer. No default is
inferred from the resource declaration or from nearby statements.

The declaration `resource HeldChoice using close_choice;` retains its existing
meaning. It selects a consuming finalizer for modeled traps. It does not opt
ordinary acquisitions into failure cleanup.

## Observable contract

The first experiment admits at most two simultaneous marked owners. Failure
cleanup runs innermost first and continues after a finalizer's admitted ordinary
refusal. The selected policy applies at each owner boundary. For two `replace`
owners, the first-acquired owner's failing cleanup runs last and its code wins.
For two `keep` owners, the original code survives both cleanup failures. Mixed
policies are deliberately outside this first slice; an explicit expansion can
express them until independent mixed-policy histories justify admission.

Successful consumption stays explicit. A successful return with a live owner
still refuses. A consuming call removes its owner **before** its refusal edge;
cleanup must never call that owner's finalizer again. A returned owner on an
acquisition refusal requires an explicit match and cannot be discarded by this
marker. Neither a valid right alternative nor an unresolved async duty is an
ordinary scalar error.

Statement-level scalar `?` and an explicit `return Err(expression)` are the first
failure sites. The propagated/returned error and every finalizer error must have
the exact enclosing error contract. There is no implicit conversion or narrowing.
`keep` does not permit an invalid provider result to bypass its domain guard.
An invalid error payload is a modeled trap, even when that error would otherwise
be discarded. Cleanup during a trap preserves the unpublished trap outcome.

Initial exclusions are loops, expression-nested propagation, dynamic returns of
a Result local while owners remain, mixed policies, helpers that take owners,
new owning return representations, async cancellation and automatic settlement
of unmarked owners. Explicit unmarked resource code retains its old behavior.

## Implementation constraints

Use an isolated experimental entry point. No normal loader, CLI, API or context
route may gain admission from a profile label alone. Expand to existing matches,
calls and explicit returns, then run ordinary Surface typing/custody checks and
actual Core admission. Never skip custody checking for an emitted program.

Resolve consuming calls and owner identity from checked bindings rather than a
list of identifier spellings. Preserve lexical shadowing and source locations;
generated temporaries must not capture authored names. Reuse the current custody
walk for any intermediate planning facts instead of creating a second independent
resource checker. Any necessary refactor must preserve old diagnostics and output
before enabling the experiment. An internal incomplete analysis is not an admitted
program or a new unchecked path to emission.

The existing error-carrying cleanup expansion can grow with return sites. Keep
the current node, call-depth and frame budgets; report expansion costs alongside
source savings. A new language construct does not justify a larger hidden runtime
or a duplicated finalizer implementation.

## Frozen checks before implementation

`client.vive.in` is the proposed two-owner `replace` client. Its behavior must
match every original lossless history through both Surface lowerings and the
manual Core control, with the same ordinary/trap distinction and all events.
The independent `keep-cases.json` adds literal error-precedence expectations; it
does not alter the original corpus. Both must run against real native and pure
scripted providers, retaining their different physical/model scopes.

The Core-reviewed `finalizer-error-cases.json` freezes eight additional literal
histories: keep/replace, primary Err(0)/Err(2), and older cleanup succeeding or
refusing. The inner finalizer physically consumes once and publishes Err(5),
outside Code 0..4. Both policies must trap with unpublished outputs and finalize
the older owner exactly once. This is an invalid **error** payload, distinct from
the earlier invalid consumed success value. Provider variants remain separately
labeled; these expectations are prospective until actually executed locally.

`source-neighbors.json` also freezes positive explicit `return Err(e)` variants
for both policies. They keep the original primary callback and complete event
history, so they can reuse the unchanged baseline and keep-policy oracles.

In addition, freeze source neighbors for missing/unknown policy, a live successful
return, discarded refusal payload, duplicate/moved owner, unmarked owner leakage,
wrong error contract, loop acquisition, nested propagation, dynamic Result return,
mixed policy and shadowed/generated names. Check invalid provider error payloads
under both policies. Require source-mapped refusal rather than silently widening
the experiment. Preserve the earlier source-refusal diagnostics and compare
unmarked emitted programs against the qualified pre-experiment outputs; if local
baseline artifacts were lost, reproduce the retained revision first.

Core's current resource ABI is unchanged. Both paired specs and compatibility
contracts need review **before public source admission**. Core currently owns
those files. Measure the complete client, bindings and contexts after behavior
qualifies; the 2× whole-agent minimum remains open even if this client gets shorter.

## Isolated implementation

`surface.compiler.failure_scopes.probe` implements the candidate outside the
normal module loader. A private typed preparation phase resolves the real owner
bindings; the existing custody walk identifies eligible failure exits after
consuming calls update their live set. Expansion alpha-renames marked owners to
avoid capture, inserts ordinary match/cleanup nodes and constructs a fresh normal
`Checked` program. That constructor redoes typing and custody without the planning
callback. Only the fully rechecked value is returned. Existing public CLI/API and
context routes have no flag or metadata shortcut to this experiment.

The isolated implementation is now qualified for the frozen finite histories;
see the [actual receipts and limits](README.md). This original proposal and its
frozen expectations remain distinct from execution evidence or a grammar freeze.

## Full-flow receiver

`check.py` queries real Core declarations and invokes the test-only `emit.py`
entry point in a separate process. It checks all 16 normal-loader refusals,
the five experimental source forms and 11 experimental refusals, and a checked
Core provider whose refusal returns the input owner. Both experimental lowerings
and independent manual Core keep/replace controls execute the literal histories.
Malformed finalizer variants change only the checked provider's error payload;
the physical provider and frozen expectations stay unchanged.

```sh
.venv/bin/python surface/tests/resources/failure-scope/check.py \
  --artifacts .local/failure-scope/qualified --lake /path/to/lake \
  --core-tools-built-from HEAD
```

Build `vive`, `nativeC` and `declarations` with the pinned Core Lake first, at the
same clean source revision. The receiver requires 945 native observations across
O0/O2/fatal sanitizers and 315 scripted Reference observations. Those are required
counts, not a pass claim; preserve incomplete/failed reports when repairing it.
