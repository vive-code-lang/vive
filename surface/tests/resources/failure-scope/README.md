# Choose which error to return after cleanup

In the [standalone example](keep.vive), `finish` consumes the owner and
returns a stored result. The caller preserves its earlier error, even if
`finish` returns a valid error of a different type. If `Cleanup(n)` is out
of range, the invocation refuses and `?` propagates the refusal.

```sh
./vive run surface/tests/resources/failure-scope/keep.vive --entry run --inputs 8
python3 -m unittest surface.tests.component.test_failure_scope_loader
python3 -m unittest surface.tests.component.test_failure_scope_gate surface.tests.component.test_failure_scope_experiment
```

Input 8 returns a stored `Err(3)`. Input 10 refuses. To replace the earlier
error instead, match the stored result and map the `Cleanup` payload into
`Code`. The [two-owner example](modules/README.md) shows where to install an
`on fail` handler and when to stop it before transferring an owner.

The last two tests check caller custody on both exits and replay the
49 two-owner histories with a scalar that shadows the second owner.
They compare Reference results and allocation attempts. The
[module replay](modules/README.md) also checks native effects.

## Retain a reader across loop exits

The [reader loop](loops/reader.vive) retains the [file owner](loops/provider.vive)
at each back edge, `break` and `continue`. On a terminal path it removes the
refusal handler before transferring the owner to `finish`. A valid close error
replaces an earlier read error only if `replace` is true. An invalid payload
refuses even if the caller would discard it.

```sh
python3 -m unittest surface.tests.component.test_loop_failure_scopes surface.tests.component.test_normal_loop_admission surface.tests.component.test_terminal_tail_sharing
```

The tests compare Reference results with the [literal cases](loops/cases.json)
and the [C observer](loops/observer.c) checks file events, finalization and
untouched output on refusal. Replacing a return with a break can change which
local binding supplies the result or which loop the control flow leaves.

If a new reader called `extra` is live when one path breaks out of the loop,
the ownership conflict names `extra`. Close it before the break. A second
close on the same path reports that `extra` is no longer live. The instruction
shown after the reason can still use the compiler’s physical slot names.

## Earlier checked failure-scope experiment

The rest of this page records the [draft sources and qualifications](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/failure-scope).

The isolated candidate removes repeated failure cleanup while keeping successful
consumption and error precedence explicit. It is **not normal Surface syntax**.
Read the [frozen proposal](PROPOSAL.md) before using the test-only entry point.

```vive
using replace first := make_choice(a,x,3);
using replace second := make_choice(b,y,4);
right := take_choice(second)?;
left := take_choice(first)?;
return Ok(Total(left)*257+Total(right));
```

`keep` preserves the primary ordinary error; `replace` selects a refusing
finalizer's code. Cleanup runs inside out and continues after an admitted
ordinary refusal. Consuming calls end custody before both exits. Invalid provider
payloads still trap even when the selected policy would discard that error.

## Qualification

Matching `b298066e` source/tools pass **945 native and 315 scripted Reference
observations**. Five source forms cover propagation, explicit `return Err(e)`
under both policies, and an authored temporary-name collision. Each runs through
both Surface lowerings; independent manual Core controls run once per policy.
The matrix preserves the original 31 histories, ten literal keep-policy cases
and eight separately frozen malformed-finalizer cases.

- Native: O0, O2 and fatal ASan/UBSan; direct tag/payload ABI, exact allocation
  requests, descriptor counts and ordered open/primary/release events.
- Reference: actual checked Core frames and a separately scripted provider;
  matching outcomes, payloads, allocation attempts, events and zero held bytes.
- Source: all 16 candidates refuse through the normal CLI; the isolated helper
  admits five and refuses 11. A real checked provider retaining the input owner
  on refusal separately refuses the proposed consuming signature.

[Retained receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/failure-scope-experiment.json)
contain 691 command receipts and all execution views. `evidence.py` reconstructs
views from actual stdout and checks them against the independent literal corpus.
One hundred repeated declaration payloads reference their identical earlier
receipt; execution outputs remain retained. Corruption tests reject wrong error
precedence, admitted invalid errors, duplicate cleanup, leaked bytes, missing
runs, timeouts, mismatched pins and false public admission.

The ordinary clients also repeat all 279 native and 93 Reference observations
at `55a4f6a4`. New normalized receipts equal the retained original runs apart
from revision metadata. Their three emitted C files are byte-identical to the
fresh pre-experiment `ca73fe1b` run.
[Preservation record](../../../../docs/research/results/failure-scope-unmarked-replay.json).

The shared cleanup-join follow-up at `a3b9f571` repeats the entire matrix with
unchanged normalized runtime observations and authority. It reduces expansion
and generated C, while O2 fixture text is unchanged.
[Translation record](TRANSLATION.md) · [complete source/context/artifact costs](COSTS.md).

## Reproduce

Build `vive`, `nativeC` and `declarations` using Core's pinned Lake at the same
clean source revision, then:

```sh
.venv/bin/python surface/tests/resources/failure-scope/check.py \
  --artifacts .local/failure-scope/qualified --lake /path/to/lake \
  --core-tools-built-from HEAD
```

Reports are saved after commands and retain failed/incomplete states. The
test-only `emit.py` consumes real retained declaration JSON; the normal CLI has
no flag that grants this syntax. Expansion resolves checked binding identities,
avoids name capture, and constructs fresh ordinary nodes. Full typing and custody
checking run again without a planning callback before the program can be emitted.

## Limits and next gate

This is a finite two-owner synchronous experiment. Loops, mixed policies,
incoming owners, expression-nested propagation, dynamic Result returns with
live owners, async settlement and unmarked-owner cleanup remain excluded.
Successful returns must settle their owners explicitly. A scalar shadowing
neighbor has a unit check; only the named five forms above have this runtime
matrix. Native physical close succeeds before injected consuming refusal; this
does not establish recovery from failed OS close or native faults.

The scripted provider is not an OS provider or a native refinement proof. No
universal resource guarantee, performance win or whole-agent token result follows
from these observations. Measure complete source/provider/context costs, then
coordinate paired specs and compatibility mappings with Core before considering
normal admission. Preserve the frozen oracles when extending the matrix.

The [bounded admission review](ADMISSION.md) maps the proposed rule to the paired
VC contracts, records Core's independent review and separates six later
unit-only source neighbors from the qualified runtime corpus.
