# Nested admission review

The bounded, read-only Opus 5.5 review examined the proposal and seven public
source files. It did not run code or inspect all dependencies. This record
separates independently reproduced findings from hypotheses and rejected advice.
The normal CLI still rejects nested bodies; this review is not an admission
receipt, a native correctness proof or a syntax freeze.

## Reproduced and repaired

| Finding | Independent check | Resolution |
| --- | --- | --- |
| Enabling the parser changed an oversized flat program's diagnostic. | The same 258-action source returned `S_BODY_PLAN` with the flag off and `S_LIMIT` with it on. Both rejected; the suggested acceptance regression was disproved by the existing flat action bound. | `766ee097` applies the new authored-action check only to the nested profile. All 26 frozen source and 18 module refusals now compare complete messages and positions under both flags. |
| A generated identity return was omitted from the elaborator's work count. | A source with 256 written/expanded actions plus its generated refusal return failed later as `S_TREE_PLAN`; the adjacent 256-total-action case passed. | `766ee097` includes generated identity returns in the `S_LIMIT` budget. Both cases have independent tests. |
| Nested terminal syntax was checked too late. | Empty children and statements after a terminal call parsed successfully, then produced frame errors during elaboration. | `766ee097` rejects these shapes before provider lookup. Flat empty-body and return diagnostics remain with the existing checker. |
| “32 nested calls” described depth as if it were a total count. | A depth-six binary tree with 63 calls passes within the action budget; a depth-32 chain passes and depth 33 fails. | Diagnostics and the admission proposal now say nested-call depth 32. The 256-action limit independently bounds total work. |
| Context did not distinguish semantic result labels from ordinary exposed words. | Named fields and ordinary locals were both present only in `roles`. | `40234e01` adds ordered `result_fields`, including an empty list for ordinary membership. Binding permutations preserve the list. The future public-tool receiver requires it in every context format. |

These checks are in [test_operation_nested_admission_review.py](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/component/test_operation_nested_admission_review.py)
and [test_operation_nested_modules.py](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/component/test_operation_nested_modules.py).
The existing independent runtime records retain their original revisions; they
are not relabeled as measurements of these fixes. Emission and public admission
have not changed.

## Advice not adopted as stated

The review proposed rejecting every internal `set` of an occupied word. The
preexisting internal-plan corpus deliberately initializes `reused` to zero, then
sets it to one after successful reuse. Those raw Core-word assignments are valid
and already qualified by the independent receiver. Surface local declarations
have stricter vacancy and per-body duplicate rules. Conflating those layers
would break a control without adding a resource guarantee. Retain both rules.

The research-only source parser and the prospective module grammar need not
share every historical diagnostic. Positional/header controls remain explicit
experiments, while the module path has one provider-independent parse. The
module grammar remains authoritative for proposed public admission; the public
receiver must use the normal CLI, never substitute a probe success. Existing
controls must remain available for comparison.

The internal profile still says `experimental-private-nested-continuation`, and
its source-form label still identifies the scoped-row experiment. This is
intentional until admission. The proposed public profile has a different name;
changing a label alone would not qualify it.

## Hypotheses checked against omitted dependencies

- Hidden literal inputs already require entry, success and refusal occupancy in
  `operation_literals.specialize`. Existing tests independently remove each bit;
  all three reject. Hidden operands remain reserved, counted and disposed on both
  ordinary initial exits.
- `CoreLibrary.names` is constructed from the same public `procedures` list used
  by projection. Actual provider-edit receivers verify that private issuers are
  absent. The `6cb751de` fresh-provider run additionally refuses both private
  issuers through the internal module loader after an actual public query. Public
  admission must replay this through the normal CLI; a hand-authored metadata
  object cannot establish visibility.
- The lexer already restricts identifiers to ASCII. Non-ASCII result labels do
  not reach row elaboration.
- Reordering provider formals is an interface edit. Semantic word labels remain
  canonical, but opaque boundary roles follow the checked provider's discovery
  order. Do not promise ABI stability under arbitrary provider edits; re-query,
  regenerate and recheck callers. The [fresh-provider holdout](PROVIDER-ORDER.md)
  now observes same-typed formal swaps and a deliberately stale admitted unit;
  normal public-route replay remains required.

## Remaining admission work

The [proposal](ADMISSION.md) and [public corpus](public-cases.json) remain gated.
Core owns the paired references. After handback, preserve the incoming descriptor
witness edition, coordinate the Surface rule and compatibility mappings, and run
normal public source/context/emission plus independent native behavior. The
prepared positive receiver is still unrun; its earlier `--closed` result proves
rejection only. Continue broader clients and complete token accounting afterward.
