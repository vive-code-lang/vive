# Future independent parameter-default and value-mode guard

Additive source-only fixture. No compiler/targets/builds run. The prior S030
RawDefault and original packet remain unchanged.

This fixture needs the proposed new checkPure parameterAllowed argument for its
one explicit opt-in mode check; it is intended to run after Root's reviewed
implementation/build, not as an old-compiler executable baseline. Main Source
controls/candidates and FENCES are the separate pre-permission baseline packet.

RawDefault.lean loads the actual checked stack-four Catalog, actual Source graph
and Frontend. All helper names come from admitted defining origins. Every
control/candidate graph must first admit normally; the candidate's successful
new Ownership check therefore precedes the counterchecks. No TypeEnv, function,
Profile or provider metadata is fabricated.

For each of four actual admissions, safe_score must pass fully omitted defaults.
The actual aggregate_relay must have scalar result, closed aggregate parameter,
empty effects and actual declaration modes all.value. Then BOTH checks must
refuse S_UNSUPPORTED:

1. Completely omitted value and parameter predicates.
2. Explicit Some closed-value predicate, but OMITTED parameter predicate.

The second check is essential: result and every local expression type are
admitted, so the remaining ALLscalar default for parameters causes refusal.
This is independent of S030's optional valueAllowed. The closed-value function
uses the real admitted environment plus the public existing scalarOrResult,
copyableRecordShape and copyableOutcomeShape predicates. It invents no type facts.

One additional direct check uses record-control.vive's ordinary, non-expression
helper body. A source override changes exactly ONE
`aggregate_leaf(value:Pair,trip:Gate)->Score {` anchor to an explicit edit record
parameter. Frontend must actually admit that complete ordinary graph before the
raw test is credited. The fixture verifies the actual parsed declaration is edit,
then invokes checkPure with BOTH real closed-type predicates present. The
transitive edit helper must refuse, demonstrating that copyability alone does
not grant parameter access authority. No disk Source or function metadata is
rewritten/constructed. The new purity mode gate reads FunctionDecl.params.

FENCES.json supplies the corresponding complete record edit/view/take neighbors,
plus the named edit HIGHER Elaboration refusal and the unchanged caller-with-own-
expression-match fence. Named non-value mode coverage must not be mislabeled as
reaching purity. Owner-consuming controls stay referenced unchanged. Every
ordinary control must admit before any refusal earns credit.

Prospective post-build invocation from core/ (not run by this agent):

```
lake env lean --run /tmp/vive-copyable-helper-parameters-proposal-20261118/RawDefault.lean /tmp/vive-copyable-helper-parameters-proposal-20261118 /home/shahzad/~~/vive/surface/tests/resources/stack-four/library.vive
```

Expected process exit0 with six PASS lines: four admitted treatments/default
checks, one real mode refusal, final summary. That covers eight parameter-default
refusals, four scalar-default positives and one transitive mode refusal. These
are expectations, not recorded results. The existing S030 RawDefault remains a
separate continuing guard of six aggregate-result refusals/four scalar defaults.
Do not replace it with this new fixture or broaden numeric/public-scheme defaults.

IMPLEMENTATION.patch is a future two-file draft only. Its parameterAllowed NONE
uses exactly env.isScalar; mode checking is activated only for the explicit new
option. Ownership passes both predicates independently. Existing effect/provider
checks and caller/site authority remain unchanged. No ABI or native proof follows.
