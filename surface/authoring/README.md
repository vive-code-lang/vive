# Surface authoring studies

How much work does it take to produce a correct program in Surface? Start with
the [evaluation criteria](../TOKENS.md) for comparing Surface with handwritten
Core. The [acceptance guide](acceptance/README.md) walks through a complete
task record, including failed attempts, repairs and provider usage. The studies
below use published tasks. A held-out comparison needs fresh tasks under the
[draft registration protocol](acceptance/REGISTRATION.md).

## Choose a study

| Question | Where to start |
| --- | --- |
| How much source does the same algorithm need? | Run the [scalar probe](#reproduce). For larger programs, compare [shared modules](modules/reuse/README.md), a [byte-record filter](bytes/record-filter/README.md) or a [counted reader](count-resource/accounting/RESULTS.md). |
| What does the agent spend writing or repairing a program? | The [scalar generation](agent-pilot/README.md) and [repair](agent-pilot/repairs/README.md) pilots use the same six tasks. The [resource pilot](resource-pilot/README.md) records a provider refusal before grading. |
| Does fetching less context make an edit cheaper? | [Context retrieval](context-cost.md) counts requests and replies. [Declaration queries](declaration-query/README.md) and [provider edits](provider-edits/README.md) measure elapsed time. The [maintenance trial](resources/maintenance/results/STUDY-01.md) counts the model requests for an actual edit. |
| Do shorter resource programs still handle the same failures? | Follow the close-error counterexample in the [writer controls](consuming-variants/README.md), then the [shared writer policy](public-owning-contracts/FINDINGS.md). Both report which observations were checked. |
| How do two authors compare with one on an application? | The [durable key-value study](../../benchmarks/studies/kv_authoring/README.md) compares Vive and Rust on the same change and counts review and repair. |

For each study, read its contract and oracle alongside the results. Primers,
protocols and submission texts are inputs to their original experiments. When
changing one, identify the new inputs and report the new run separately. The
[evidence guide](../../docs/artifacts/README.md#restore-evidence) explains how
to restore raw observations by study. For the current language and editing
commands, use the [Surface guide](../README.md) and [editor guide](../EDITING.md).

## Check current source before a lock

The installed checks use ordinary expressions without a trailing `?`.
A failed call still propagates unless an explicit handler such as
`match try` handles it. For the previous spellings and historical token
counts, use the [earlier clients](https://github.com/vive-code-lang/vive/tree/3ccdfeac5f/surface/authoring).

Run `python3 surface/authoring/prelock.py --vive "$compiler"` with an
installed Vive launcher and a C compiler. The [direct checks](prelock.py)
distinguish duplicate tuple names from repeated discards and nested
shadowing at the point of use. Plain and quoted spellings of the same
name conflict. Braces belong at the use site, not in the binder, even
when the names are distinct. A second check forwards a caller's
byte layout through two fragments. The caller, relay and reader use
different layouts under the same name. A short view must refuse even
when the relay's narrower layout would fit. A second caller changes
the byte order without changing either fragment.

On Linux, run `python -I surface/tests/lexical_observations.py` with the
candidate wheel installed and both Clang and GCC on `PATH`. The
[binding check](../tests/lexical_observations.py) compares each result
with the source expectation. Agreement between the interpreter and both
native compilers is not enough: all three can read the same wrong place.
The Linux build and runtime comparisons save `lexical_observations.json`
and `lexical_observations.exit` alongside the timing results. A mismatch
fails the comparison without discarding the measurements.

Run `python -I surface/authoring/tuple_lenders.py` in the same environment.
The [lender check](tuple_lenders.py) gives one column to a worker parameter
and leaves the other as a capture. The parameter must return 7 and the
capture must return 11 or 13. Naming the wrong column as the loan source
must fail at export, even when both columns spell `first`. The comparison
runs both checks even if one fails, saving `tuple_lenders.json` and
`tuple_lenders.exit` separately.

Supply a compound argument as a group. In `n == goal * 2`, passing
`(1+1)` selects row 4. Changing that row's price changes the total
from 32 to 27. Passing `(1+0)` selects row 2 instead, so the same edit
leaves the total at 30. Both orders of the surrounding `&&` must agree.
Ungrouped `1+1` and `0||true` must be diagnosed, not pasted into the guard.
The [previous binding checks](https://github.com/vive-code-lang/vive/blob/8bf675fc87/surface/authoring/prelock.py)
preserve the old behavior for comparison.

The named ordinal checks iterate the supplier's catalog in an imported
fragment. Compare each member's assigned value with the requested code
and use the matching name to choose a layout. `nameof` returns bytes,
not a static name. With `B=2 C=7`, the layout selected by 2 occupies
six bytes. Swapping the wire values selects the eleven-byte layout
instead. Renaming `B` and its layout together preserves the original size.
Both wire values are checked so a fragment that always picks the first
declaration cannot pass.

Two installed library clients check behavior through the public API.
A two-row lookup skips a padding byte and packs four two-byte cells.
With a short table, the last lookup must refuse after writing exactly
three cells. The heap client inserts keys out of order and drains them
in descending order, exercising both early termination and repeated
updates to the current heap position.

The report identifies the tested compiler. Inspect both Reference and
native results against the independent expectations. These cases cover
specific source paths, not every expansion or the entire release suite.

### Compare public controls

From the repository root, use the [authoring dependencies](requirements.txt),
Clang and absolute paths to installed compilers. Each client writes a JSON
report. Preserve failures, the exact compiler revisions and the report
alongside the process exit status.

```sh
python3 surface/authoring/compatibility_trial.py --before "$draft522" --vive "$compiler"
python3 surface/authoring/migration_trial.py --previous-sdk "$old_sdk" --vive "$compiler"
python3 surface/authoring/authoring_trial.py --vive "$compiler"
python3 surface/authoring/blood_trial.py --blood "$blood" --vive "$compiler"
python3 surface/authoring/blood_trial.py --blood "$blood27" --blood-release 0.0.27 --vive "$compiler"
python3 surface/authoring/blood_trial.py --blood "$blood28" --blood-release 0.0.28 --vive "$compiler"
```

The first client keeps the callers fixed while changing providers, mode
names, set members and inferred widths. The second checks the
[upgrade workflow](../../docs/migration.md#preview-a-checked-upgrade),
including a changed worker behind an unchanged public signature.

The authoring client compares explicit and compact files with structured
body edits. It counts the task, guide, queries, scaffold, unsuccessful
attempt, replacement and verification separately from final source size.
The [Blood 0.0.26](https://github.com/anomalyco/blood/releases/tag/v0.0.26)
comparison covers batching, typed refusal, a big-endian field and a budgeted
prefix. Set `blood27` and `blood28` to the respective
[0.0.27](https://github.com/anomalyco/blood/releases/tag/v0.0.27) and
[0.0.28](https://github.com/anomalyco/blood/releases/tag/v0.0.28)
executables. Use the same sources, repair and observations for all three.
The client records the requested
release and the actual banner. A mismatch fails the comparison rather
than substituting another release. Count definitions separately from the
driver and repair traffic.
These are public scripted controls, not samples of agent behavior, provider
usage or substitutes for held-out evaluation.

Two changes in Blood 0.0.28 matter when extending these controls.
[Seed each scheduling trial](https://github.com/anomalyco/blood/pull/12483)
so replay does not depend on the trials that ran before it. The Vive
[provider replay](replay_trial.py) records the decisions themselves;
keep doing that even if the driver starts sampling them. When a
[failure occurs only in a batch](https://github.com/anomalyco/blood/pull/12517),
keep the batch, its order and the failing observation. A passing
single-file replay does not supersede that result. Neither change
requires new syntax.

### What the public controls distinguish

The Linux x86-64 development build for draft 523 passed 26 observations
in each arm against Blood 0.0.26 (`9278c48e`). The first Vive debit
attempt had not handled refusal. The corrected control checks it rather
than dropping that case. Across the four tasks, definitions alone cost
301 tokens for Blood, 238 for explicit Vive and 185 for compact Vive
with either `cl100k_base` or `o200k_base`. Those counts exclude drivers,
manifests, compiler feedback and repair.

The [installed Linux candidate](https://github.com/vive-code-lang/vive/actions/runs/52516873760)
at `89395ec095` reproduced those counts and all 26 observations per arm.
For the batching repair alone, counting the broken and corrected file
cost 182 tokens in Blood (including its namespace), 156 in explicit Vive
and 126 in compact Vive under either tokenizer. Starting from the same
broken compact file, `vive edit` used 189 tokens with `cl100k_base` and
187 with `o200k_base` for inspection, the new body, both commands and
replies. It also rejected
a stale write without changing the repaired file. The stale probe is
excluded from both totals.

The separate [scripted comparison](authoring_trial.py) counts visible
requests and replies for generation and repair of both `update` and
`override`. Each cell sums four interactions. The [installed runs](https://github.com/vive-code-lang/vive/actions/runs/52529718140)
used the same candidate and `tiktoken` 0.12.0. Timing fields can change
the totals between runs.

| Run | Tokenizer | Explicit source | Compact source | Structured edit |
| --- | --- | ---: | ---: | ---: |
| Development | `cl100k_base` | 4357 | 4384 | 6041 |
| Development | `o200k_base` | 4354 | 4380 | 6076 |
| Linux x86-64 | `cl100k_base` | 4252 | 4278 | 5936 |
| Linux x86-64 | `o200k_base` | 4247 | 4274 | 5970 |
| macOS ARM64 | `cl100k_base` | 4301 | 4326 | 5987 |
| macOS ARM64 | `o200k_base` | 4299 | 4324 | 6025 |

Use explicit arguments when position matters. A smaller final file
did not recover the cost of extra context here. Choose a checked edit
for its stale-input and validation guarantees, not an assumed token saving.
Neither comparison measures model reasoning or a production workload.

### Replay a provider interruption

```sh
python3 surface/authoring/replay_trial.py --vive "$compiler" --failure "$out/failure.json"
python3 surface/authoring/replay_trial.py --vive "$compiler" --record "$out/run.json" --case short-interrupt --order right-first
python3 surface/authoring/replay_trial.py --vive "$compiler" --replay "$out/run.json"
```

The provider observes both delivery orders for each of 14 scenarios.
Replay compares the new observation with the saved one and the independent
model. It does not reproduce OS thread scheduling, process death or signals.
The recovery observer separately enforces one allocation request of eight
bytes, at most eight explicit copy bytes and zero copies on allocation
denial. This includes explicit `memcpy` and `memmove` in the export and
included headers, not scalar stores, optimizer copies or library internals.

## Compare pre-lock spellings

With the [authoring dependencies](requirements.txt) and a Linux Vive wheel,
run `python3 surface/authoring/syntax_trial.py --vive /path/to/vive`.
The [trial](syntax_trial.py) counts each complete source with `cl100k_base`
and `o200k_base`. On the `15cc823c2b` compiler, both tokenizers gave the
same counts. A local named override shortened 52 tokens to 51, explicit
mode parentheses kept 54 and a recovery binding shortened 69 to 66.
These three alternatives are text experiments only. The trial runs the
existing controls, not a parser for the proposals. Keep the current
spellings until repair costs and ownership behavior justify an extension.

The existing `.=` update took 38 tokens versus 40 for the explicit call.
Both forms returned 5 on input 4 and refused at the largest word in
Reference and native code. Distinct byte and cell domains rejected a
swapped argument without a new operator. Separate nested generic controls
check the maxima of unsigned and signed aliases. They do not establish
that a draft migration preserved the binding selected by a fragment.

The same trial checks both exits of a mixed result group. Prefer
`-> low high:u8, count:word ! count, tag code:u8` in new code. Omitting
the commas in this example must not narrow `count` on refusal. The trial
packs all three outputs in order and compares each backend with an
independent expected word. A second control forwards a byte to a wrapping
generic helper: at 255, adding before widening gives 0, while widening
before adding gives 256. Choosing a wider return type is not a substitute
for choosing the operation's width.

### Check recovery before proposing a new binding

Run `python3 surface/authoring/recovery_trial.py --vive /path/to/vive
--runtime /path/to/runtime` with matching headers (the installed Python
package exposes `vive.runtime`), the authoring dependencies and a C11
compiler. The [trial](recovery_trial.py) expands two text fixtures to
independently written `match try` controls and requires byte equality.
Only those controls run. Compare both exits, overflow in either arm and
the [owner observer](recovery/observer.c). It checks the original allocation
is freed exactly once, allocation refusal does not free anything, and
failure leaves the native output untouched.

Use `match try` for now. The text-only alternative saves three tokens
on the scalar example and five on the owner example with both tokenizers.
The fixed-input binary sizes measure the controls only. The comparison
does not establish a benefit for authoring or repairing complete tasks.

## Reproduce

Run the six-task scalar probe from the repository root with Python 3.11+, the
[pinned Lean toolchain](../../core/lean-toolchain) and a C compiler (`cc`, or
set `CC`). The first run may download tokenization data. No model credentials
are required.

```sh
./dev build surfaceCompiler nativeC
study=$(mktemp -d)
python3 -m venv "$study/venv"
"$study/venv/bin/pip" install -r surface/authoring/requirements.txt
"$study/venv/bin/python" surface/authoring/run.py \
  --artifacts "$study/artifacts" --report "$study/report.json"
```

The [runner](run.py) checks both implementations of each [task](tasks.json)
against an [independent expected result](oracles.py). Each input runs through
the Core interpreter and through native C at `-O0` and `-O2` for each
language. A refused call must preserve the caller's output word. A successful
Boolean false writes zero.

Expect six lines reporting passing cases, followed by one summary per
tokenizer. `passed` in `report.json` records that the behavior checks and
counting completed. Read `summaries` for the source ratios. A failing command
records its stage and error in the report, with subprocess output under
`artifacts/logs`. Use a new artifact directory for another run.

## Measured development result

The [original report](../../docs/spec/results/surface-authoring.json) covers
227 inputs. It counted each complete authored file, including declarations,
checks, helpers and formatting. Both `o200k_base` and `cl100k_base` counted
286 Surface tokens and 453 handwritten Core tokens. The median of the six
paired Surface/Core ratios was 0.670, above the target of 0.50. The report
also counts the output of an API query separately from the source files.

The command above measures the files in your checkout. For example, the
[original Core controls](https://github.com/vive-code-lang/vive/tree/b823d213275a5f276cf57bf217f96a5fe8a14398/surface/authoring/core)
included an `import storage` line in each file. Removing those lines saves
three tokens per task under each tokenizer. The
[original study notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/authoring/README.md#measured-development-result)
give the per-task counts for that run. Its Git base and pending files are
recorded in the report.

## Check saved pilot records

From the repository root, these readers check the saved observations and usage
with Python alone. They make zero provider requests.

<!-- vive:run -->
```sh
python3 surface/authoring/agent-pilot/validate.py \
  docs/spec/results/surface-agent-pilot-corrected.json \
  docs/spec/results/surface-agent-repairs.json
python3 surface/authoring/resource-pilot/stopped.py \
  --check docs/spec/results/surface-resource-agent-stopped-v2.json
```

```text
docs/spec/results/surface-agent-pilot-corrected.json: validated
docs/spec/results/surface-agent-repairs.json: validated
PASS: stopped request, actual usage and absence of language grading
```

To recount the
visible text as well, use the Python environment from the scalar probe and
add `--counts` to either command.
