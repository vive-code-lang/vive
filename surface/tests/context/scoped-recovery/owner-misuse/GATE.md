# Additive admission gate — frozen before execution

The [completed result](results/summary.json) passes at `340fc3fc0`: eight actual
actors, including both Source modes and the precise Core refusal, with a
successful process exit. Positive programs remain admitted. All 26 retained
files pass download, standard restore and bounded raw-stream inspection. These
static controls remain separate from the completed 662-command behavior matrix.

This gate is separate from the completed sixteen-history/662-command campaign.
The independently derived [cases](cases.json) fix both negative whole programs,
their positive anchors, exact owner token locations and refusal causes. No
behavioral oracle, language rule, ABI or completed producer is changed.

Root selects the actual fbc/df857 tools through build approval `82309b561` and
intake `7b33caca8`; the compiler tree must remain `2952ec757`. Verify exact selected
source bytes, current Core tree, producing revision and tool bytes/identities
before and after. The Python executable's canonical bytes and identity, logical
invocation link and path association are also checked; ordinary stdlib/Lean/OS
installation trust remains explicit. No tool rebuild or artifact delta is permitted.

The eight ordered actors are:

1. Actual Core check of the unchanged local declaring provider.
2. Full Core `--snapshot` of that provider: exact single-source closure and the
   complete independent Reader interface, retaining every field and scalar type.
3. Normal-Python Source check of `positive-source.vive`.
4. Normal-Python Source check of `source-take-twice.vive`.
5. Optimized-Python Source check of the same positive.
6. Optimized-Python Source check of the same negative.
7. Actual Core check of `positive-core.vive`.
8. Actual Core check of `core-take-twice.vive`.

Source actors reuse the exact `ce8f67934` ordinary `--_source` helper against the
fresh saved Core snapshot. Record each child's optimization before language
imports and require zero preimported compiler modules. The child performs normal
whole-program checking and custody; it does not query Core or invent an interface.
Positive check replies include all six functions (three declarations and three
bodies). The helper's negative exit is 2, with empty stdout and its structured
rejection on stderr. It must have the frozen `S_RESOURCE` message and h23:25;
syntax, missing-library or bounded-profile refusals are not substitutes.

The Core positive must admit with the same provider. `FrontendMain.lean` maps
checked-graph exceptions to exit 1. The negative must return that exit and
the actual checked-graph rejection containing the exact unavailable-h message,
without a successful admission stream. Validate the independently frozen h6:21
source token separately; do not invent a printed procedure/pc location.

Freeze argv, cwd, environment and input selections before the first actor.
Retain stdout/stderr, exit codes, mode evidence and first failures. There are no
Reference/native executions, C builds or owned executables in this gate. A
source-only packet or successful positive does not count as either refusal.

After review, run the maintained driver at a clean fixed revision with fresh
artifacts. It registers all eight actors before the first target:

```sh
.venv/bin/python -B surface/tests/context/scoped-recovery/owner-misuse/check.py \
  --source-revision FULL_REVIEWED_GIT_REVISION \
  --artifacts "$PWD/.local/object-model-research/scoped-recovery-owner-admission-01"
```
