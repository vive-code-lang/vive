# Call-local output words

These experiments compare the retired Python emitter’s ordinary, temporary-output and lazy-local storage policies. The replay tools load that compiler and its caller from Git. New reports identify the Python revision in `storage_compiler_revision` and record the Core tool revision separately. The slot-budget receiver selects the original regression or repair revision with `--expect`. It retains the original emitted Core and writes a separate `.replay.vive` for the current Core loader, preserving mapped line numbers when removing the retired storage import.

Current Lean Surface has one storage policy for each call strategy. Its provider and byte-window tests exercise inline and shared calls directly.

The Python experiment avoids initializing fresh scalar Core-call outputs at function
entry. A selected payload is copied before the temporary is dropped; existing
payload guards, consumed-input restoration and owner custody remain intact.
Its baseline uses ordinary Python emission. Read the [lifetime contract](CONTRACT.md).

Independent Core review subsequently found an accepted-source slot-budget
regression at `5dcdcdfe`: ignored payload snapshots add one scratch per acquisition.
The [boundary receiver](slot-budget/README.md) reproduces it. The repair retains
ordinary storage for ignored guarded payloads without allocating another slot.
At `11bdac21`, both repaired combinations pass 60 Reference/180 native budget
observations each; the output-only replay also passes all 266/798 scalar and
532/1,596 failure-scope resource observations. See the
[repair receipts](../../../docs/research/results/output-slot-budget/).
Fresh retained-owner checks add 100/300 observations at `d2feda4b`. Independent
transition/older-owner holdouts add 300/900 across normal, output-only and lazy
modes at `4b1b6cd5`; the Core reviewer separately closed the opt-in review on
public `d2feda4b`. The candidate remains opt-in: normal CLI admission/emission
has not switched. Earlier results below retain their original source revisions.
The [actual-Core word-custody lemmas](PROOF.md) cover scalar
copy/drop placement under explicit assumptions, not the full compiler.

The implementation is `876e0878`; literal loop/branch cases were frozen at
`e80a1b94`. Normal source admission still runs through `load` and the checked
provider declaration. `emit.py` selects the experiment without adding a public
language option. Shared Surface helper arguments and returns retain their ABI.

## Independent behavior

Both inline and shared emission pass these retained literal oracles:

| Corpus | Reference | Native |
| --- | ---: | ---: |
| New loop, branch, repeated-actual and Core Fault cases | 50 | 150 |
| Three consumed-input exit masks | 192 | 576 |
| Singleton and absent scalar payloads | 24 | 72 |
| Original failure-scope resource histories | 315 | 945 |
| Additional resource source forms | 217 | 651 |
| Retained-owner transitions and payload-guard holdouts | 60 | 180 |
| Retained-owner helper loops | 40 | 120 |

Native observations cover Clang 18 at O0/O2 and fatal ASan/UBSan. Resource traces
retain allocations, finalizations, event order and unchanged output sentinels.
Core Fault stays distinct from a modeled Surface trap in Reference; the native
boolean transport does not recover that distinction. Actual source/tool revisions
remain in the [receipts](../../../docs/research/results/temporary-words/).
The older normal-emitter loop baseline has another 50/150 observations. After
merging Core through `a94d52e6`, rebuilt `4bbdcf56` tools pass a fresh 50/150
loop run and 40 resource Core rechecks with byte-identical C exports. This
reconciliation does not relabel the earlier runtime receipts.

Mutation controls remove snapshots, drops, input restoration and payload guards.
Both strategies reject a missing drop on a repeated call and a missing restoration
before ordinary scratch cleanup. Missing snapshots and guards remain Core-admitted
but fail the literal behavior oracle in Reference and all three native profiles.

A useful boundary control moves a guard before dropping an unused scalar output.
Its six histories remain equivalent. Core allows scalar joins to lose definite
occupancy and permits unused scalar locals at return; it does not promise to
reject that harmless edit. This does **not** relax affine resource checking. The
experimental emitter deliberately maintains its stronger vacancy invariant.

## Measured limits

The four scalar fixture executables have unchanged O2 text and file sizes. The
two resource clients show a small text reduction, including the observation host:

| Fixture | Before text | After text | Handwritten Core text |
| --- | ---: | ---: | ---: |
| Replace primary error | 4,553 B | 4,505 B | 4,393 B |
| Preserve both errors | 4,569 B | 4,537 B | 4,409 B |

Each resource C translation unit loses 2,030 bytes; its entry symbol loses 44
bytes. Whole-section layout produces different text reductions. Both
strategies have the same measurements; executable files remain 21,680 bytes. These are instrumented fixture sizes,
**not** a smaller database deployment, compile-time result or whole-agent token
win. Further work must close the remaining 112/128-byte text gaps and measure
representative programs. See the retained `measurements.json` commands/results.

## Reproduce

Build the Core executables with its pinned Lake first. Use fresh ignored artifact
directories. `check.py` requires the current clean source revision to match the
recorded tool build revision; the mutation receiver also accepts an earlier build
when `core/` is byte-for-byte unchanged in Git.

```sh
.venv/bin/python surface/tests/temporary-words/check.py \
  --lake /path/to/core/lake --core-tools-built-from HEAD \
  --emitter temporary --suite loops --artifacts .local/temporary-loop-replay
.venv/bin/python surface/tests/temporary-words/mutations.py \
  --lake /path/to/core/lake --core-tools-built-from HEAD \
  --artifacts .local/temporary-mutations
.venv/bin/python -m unittest discover -s surface/tests \
  -p 'test_temporary_word_evidence.py'
```

The scalar receiver also accepts `consumed-ok`, `consumed-err`, `consumed-both`
and `singletons`. Add `--normal --temporary-outputs` to the failure-scope receiver,
or `--temporary-outputs` to the retained-transition and owner-loop receivers.
Their literal expectations and wrong-code controls remain unchanged. Archived
experimental receipts have a distinct format that cannot pass as normal-CLI
qualification. Failed initial harness assumptions are corrected in `af265ddd`;
no expectation was changed to accept compiler output.

## Compatibility and next work

This placement experiment preserves the source grammar, domain checks, public
outcomes, owner contracts and Core call ABI in paired draft 70 / contract 72.
VC-001–004, VC-013 and VC-015 still require the same behavior and target admission.
Neither companion spec nor the `b69890b9`/409-source review needs a new semantic
revision for an opt-in lowering experiment. No resource instruction or Core
implementation was modified.

The optional Opus review was unavailable because of its session limit. Request
an independent review of the published candidate, qualify any normal switch
through the public CLI, and continue optimizing only with matched behavior and
size evidence. Keep broad resource/async and whole-agent acceptance gates open.
