# Two-owner authoring control

`core.vive` is a handwritten Core client for the frozen
[42-case resource contract](../../../tests/resources/nested/README.md). It was
written from the observable contract and literal cases, not transformed from
Surface's emitted Core. The shared provider and independent file observer are
unchanged. The complete qualification and source comparison are now retained below.

The client checks the same input and provider bounds, reads the outer owner
while the inner owner is live, consumes the inner owner first, and preserves
operation, outer-close and inner-close causes in their original report slots.
An ordinary failure containing zero stays a failure. Modeled traps publish no
result and finalize every still-live owner, ignoring ordinary cleanup results.
A consumed owner is never finalized again after a returned-payload guard fails.

This control merges equivalent flow branches and omits the Surface fixture's
statically false loop. That is allowed in a behavior comparison; reproducing
unnecessary syntax would inflate the Core denominator. Source comparisons must
also show a minimized Surface treatment before crediting those simplifications
as a language advantage. Neither treatment establishes general equivalence or
a held-out authoring result.

During initial admission, the handwritten client needed three source repairs:
the empty exit spelling, retained input words on both exits, and deferring output
publication until all trapping guards had passed. These attempts are not hidden
whole-agent savings; this study does not measure agent repair cost. The final
source admits through Core's checker. Reference and native execution results
retain their actual source and tool revisions below.


## Qualified comparison

At source `67dceb80`, using Core tools built at `cd6136a1`, the handwritten
client passes 42 reference and 126 native observations per compiler. The
simplified Surface client passes 84 reference and 252 native observations per
compiler across inline/shared calls. Clang and GCC both cover O0, O2 and
ASan/UBSan. Both detect an admitted wrong-owner read that preserves the close
counts but changes the value and event identity. Foreign trust refusals remain
checked; the Surface replay also retains the original twelve source refusals.

The first two Core runs matched ordinary observations but failed the final
mutation stage because the harness used an absolute import. They remain failed
records. The corrected complete replays do not replace or relabel them.

| Complete source | cl100k | o200k |
| --- | ---: | ---: |
| Original Surface compiler fixture | 629 | 619 |
| Simplified Surface client | 524 | 515 |
| Handwritten Core client | 770 | 776 |
| Shared provider, counted once per treatment | 319 | 315 |

Simplified Surface/Core ratios are **0.681 / 0.664**, or **0.774 / 0.761** when
including the shared provider. The original fixture's client ratios are
0.817 / 0.798. The minimum 2x gate remains unmet. Contracts, comments, helper
bodies and provider setup are counted; generated Core is never the denominator.
`minimal.vive` removes the original dead loop and private helper, combines equal
flow branches and removes an unnecessary initialized temporary. It keeps every
input/provider guard, cause, event and cleanup obligation in the frozen oracle.

This is one visible development task, not held-out authoring or general
behavioral equivalence. The earlier original Surface replay retains its older
source/tool basis. Tokenizers are pinned to tiktoken 0.12.0. No teaching, query,
repair, compilation, runtime or deployment-size saving is measured here.

[Complete behavior record](../../../../docs/spec/results/surface-nested-authoring.json)
and [source counts](../../../../docs/spec/results/surface-nested-authoring-source.json)
are checked against the unchanged literal cases. `count.py` additionally checks
that counted files match the Git source that actually passed qualification.

To recount the historical inputs, use a clean checkout of
[`7ab091b4`](https://github.com/vive-code-lang/vive/tree/7ab091b48ea83e379f94c3c7646e2ff60ce114cb) with its
Git history. The shared provider has changed since these controls were qualified.
Run from that checkout's root with `surface/authoring/requirements.txt`
installed in `.venv`. The first two commands also require the matching Lake
executable and Core tools. Substitute their path and build revision.

```sh
python3 surface/authoring/resources/nested/qualify.py --lake /path/to/pinned/lake \
  --cc clang --artifacts /tmp/vive-nested-core --report /tmp/vive-nested-core.json \
  --core-tools-built-from FULL_BUILD_REVISION
python3 surface/tests/resources/nested/replay.py --minimal --require-clean-source \
  --lake /path/to/pinned/lake --cc gcc --artifacts /tmp/vive-nested-minimal \
  --report /tmp/vive-nested-minimal.json --core-tools-built-from FULL_BUILD_REVISION
.venv/bin/python surface/authoring/resources/nested/count.py --output /tmp/vive-nested-counts.json
```

Build Core's `vive`, `nativeC` and `Vive.Core.Declarations` at the recorded
revision first. Keep tracked source and HEAD unchanged during each replay.
Use fresh artifact paths; a missing stage or interrupted report never passes.


## Existing inference follow-up

`inferred.vive` removes the three private parameter annotations from `combine`.
The already implemented exact monomorphic inference recovers them from calls;
public domains, prototypes and return contracts remain explicit. Source
`5486dd65`, with the same `cd6136a1` tools, passes 84 reference /252 native
observations per compiler, both call strategies, all original refusals and the
admitted wrong-owner control. No compiler implementation changed.

Complete client source falls by 18 tokens to **506/497**. Against the same Core
control, ratios are **0.657/0.640**, or **0.758/0.744** including the provider.
The minimum 2x gate still fails. This is a later treatment of the visible task;
it does not overwrite the explicit client's counts or evidence.

[Behavior record](../../../../docs/spec/results/surface-nested-inferred.json),
[source counts](../../../../docs/spec/results/surface-nested-inferred-source.json).
Run the replay above with `--inferred` instead of `--minimal`; run `count.py`
with `--inferred` to include this separately qualified treatment.

A [flat multi-scrutinee sketch](flat-match.txt) would save only six more tokens
in this example. It is **unimplemented and unexecuted**; its grammar,
exhaustiveness, evaluation order and compiler cost have not been qualified.
[The source screen](../../../../docs/spec/results/surface-flat-match-screen.json)
is reproducible with `screen.py --output /tmp/vive-match-screen.json`. Keep the
existing syntax while [reusable module contracts](../../modules/README.md) receive
independent acceptance cases. This single screen does not rule out a larger
benefit from multi-scrutinee matching on other workloads.


## Stronger reviewed Core control

Jeff's source review suggested sharing the read-result guard and replacing the
outer-cause branches with Core's existing conditional selects. The separately
frozen `core-compact.vive` retains the original checks and cause positions. At
source/tools `511f8eab`, both compilers pass 42 reference /126 native observations,
two trust refusals and the admitted wrong-owner control. The original control
remains unchanged.

The revised Core client costs **740/745** tokens. Against this stronger control,
inferred Surface's 506/497 tokens give ratios **0.684/0.667**, or **0.779/0.766**
including the provider. These supersede the more favorable ratios against the
earlier denominator; the later helper control below is stronger still. The minimum 2x target
and whole-agent gate remain unmet. Further Core improvements must be qualified
and retained separately rather than excluded to protect a Surface result.

[Behavior record](../../../../docs/spec/results/surface-nested-compact-core.json),
[reviewed counts](../../../../docs/spec/results/surface-nested-reviewed-source.json).
Use `qualify.py --compact` for this client and `count.py --inferred --compact-core`
to reproduce both sets of ratios after validation.


The first counting records store their Git base but did not capture a separate
clean counting-tool receipt. In particular, the inferred client/replay was at
`5486dd65`, while its counting support was committed later at `00108706`. Do not
read that base field as certification of the helper working tree.
[The fresh reproducible count](../../../../docs/spec/results/surface-nested-reproducible-counts.json)
records committed counting code, all clean tracked inputs and the selected
comparison arms. It reproduces the figures without relabeling any execution or
claiming a missing historical receipt was recovered.

## Checked-close helper control

Jeff's Technical Director supplied a further ordinary Core implementation,
frozen separately as `core-helper.vive` at `0ee5f611`. Its private checked-close
helper consumes the owner on both exits, preserves ordinary refusal zero and
validates returned codes before combining causes. It uses existing Core calls;
there is no new primitive or hidden provider behavior.

At source `4f458f95` / Core tools `9afe4767`, Clang and GCC each pass all 42
reference / 126 native observations, both grant refusals and the admitted
wrong-owner control. [Complete evidence](../../../../docs/spec/results/surface-nested-helper-core.json)
retains exact values, event order, finalizations, live owners and trap outputs.

[Locally reproduced counts](../../../../docs/spec/results/surface-nested-helper-counts.json)
give **638/638 Core tokens**, versus inferred Surface's **506/497**. The current
strongest qualified comparison is therefore **0.793/0.779**, or **0.862/0.852**
including the shared provider once. These figures still miss the minimum 0.50
gate; whole-agent costs and unseen authoring tasks remain unmeasured. All earlier
sources and observations are retained as distinct controls.

Run `qualify.py --helper` for this source and
`count.py --inferred --compact-core --helper-core --output /tmp/vive-counts.json`
to count all qualified arms. Counting code and every listed input must be
committed and unchanged; the record binds that counting revision separately
from the execution revisions.
