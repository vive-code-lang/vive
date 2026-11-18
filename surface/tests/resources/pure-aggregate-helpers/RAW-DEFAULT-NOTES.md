# Additive true-default purity guard

RawDefault.lean is source-only, uncompiled and unrun by this agent. It is additive;
the original seven packet files and five metadata files are untouched.
Suggested subject: `test(surface): retain default scalar purity contracts`.

The fixture loads the actual checked Core Catalog with Provider.Catalog.load,
then loads and normally admits each record/named control/candidate graph through
ModuleGraph.load and Frontend.admit. It uses that exact admission's TypeEnv and
checked function array. Private helper names come from the matching defining
module/name in linked.origins, rather than a guessed generated spelling.
The present single-module private types yield unqualified names, but origin
lookup retains the defining authority if internal qualification changes.

For each of the four actual admissions:

* Templates.checkPure on the actual scalar helper safe must ADMIT with ALL optional
  arguments omitted. This prevents an always-rejecting default checker passing.
* The actual pair_relay must be an ordinary Source function with empty effects,
  value/scalar parameters, a validated copyable record result and a result that
  does not satisfy scalarOrResult. Calling the same checker on it with ALL
  optional arguments omitted must refuse S_UNSUPPORTED.
* Named treatments additionally check actual choice_relay in the same way using
  the validated copyable outcome shape.

Six aggregate default refusals and four scalar default controls are required.
No environment, CheckedFunction, provider JSON, value predicate, or Profile is
constructed. The only root HashSets name real helpers recovered from the admitted
linked origins. No specialized Ownership predicate is passed into these checks.
No old scalar-only diagnostic phrase is asserted: Root may generalize wording;
only the actual S_UNSUPPORTED diagnostic code is required. All error branches
use explicit do blocks, including the multiline calls.

After the separately reviewed change is built, intended invocation from core/:

```
lake env lean --run /tmp/vive-pure-aggregate-helpers-proposal-20261118/RawDefault.lean /tmp/vive-pure-aggregate-helpers-proposal-20261118 /home/shahzad/~~/vive/surface/tests/resources/stack-four/library.vive
```

Prospective postchange process exit0 with eleven PASS lines: six aggregate
refusals, four admitted treatments/scalar controls, final summary. This is not a
reported run. Prechange the first control can pass default checks, but normal
Frontend admission of the first candidate should refuse at the current purity
closure; the complete fixture therefore cannot pass yet. Preserve that baseline
rather than treating a default refusal alone as feature success.

This checks the shared checkPure default used by numeric-template/public-scheme
paths. It does not itself instantiate a numeric template or execute native/Core
procedures; their existing tests remain separate. Ownership's specialized caller
must admit the actual candidate first, and the default checker must then reject
its same aggregate helpers. Helper parameters and the separate caller-with-own-
expression-match fence remain unchanged. No aggregate public ABI, provider
authority or extra purity theorem is claimed.
