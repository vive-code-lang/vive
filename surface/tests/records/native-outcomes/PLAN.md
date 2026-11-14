# Producer packet handoff (#425)

Four files only, under `/tmp/vive-native-compound-packet-next`. Root is the
integration owner. Freeze `source.vive`, `CASES.json`, `CONTRACT.md` and this plan
before production. No repository, HEAD/index, compiler, Core, cache or tool edits;
no target calls, builds or qualification harness. No Rust outputs were created.

Eight prospective raw producer histories plus three static actors are bounded
here. Scalar/Bool input words only. Named Have carries an active true Bool and
full UMAX with two trailing zeros; Mixed covers Code/record/Bool field order.
Result record-success and record-error arms are both covered, alongside ordinary
Err0 and all-zero Ok0. Private helper and record/outcome reassignment snapshots
provide composition without adding count machinery to this first slice.

Root's `/tmp/vive-native-compound-dev-425/before` compatibility captures are
separate controls, not the source of these oracles. Source spelling was reviewed
against existing fixtures only; it has not been loaded by the target. If Source
syntax/admission needs repair before freeze, review it explicitly; do not use
compiler output to manufacture or adjust the numerical arrays.

## Prior semantic reuse, not inherited raw scores

- `surface/tests/records/outcomes/public/packets.vive` and public CASES provide
  Result/Reply semantics and snapshot/public-visibility patterns. Their Pair/Code
  layouts differ from this Payload/Report; old scalar wrapper scores are not raw
  tag/record/padding expectations here.
- #418 signed records supplies prior signed/U/Bool and snapshot semantic controls.
  #419 `signed-record-payload-through-scalar-wrapper` and #422
  `record-outcome-count-helper-scalar-wrapper` remain separately reusable finite
  wrapper controls. They are not recounted as new raw producer oracles.
- Err0, inactive zero padding and unchanged nominal/public visibility are existing
  obligations. New producer API layouts legitimately change only selected newly
  admitted compound-output entries. No record-bearing input promotion follows.

## After Root review/freeze

1. Preserve normal Source eligibility and all owner/provider/host/view/private
   operation exclusions. Keep nested-outcome payloads and compound CLI JSON out.
2. Review selected public schemas/tag order/domain closure and relative record
   offsets against the manual packet before binding physical formals/headers.
3. Future qualification must retain actual Source/Core/Reference commands and
   generated-header pointer/value consumers, checking outer status as well as
   every word. Inline/shared and optimization repeats do not add histories.
4. Keep three static actors and the planned admitted raw-field route fault
   separate from eight ordinary histories. Never rewrite the unchanged fault
   oracle after observing a mutant. Preserve actual failures/diagnostics.

Suggested fixture commit after Root review:
`test(surface): freeze native compound outcome producers`

## Pre-freeze review correction

Root found that an authoring draft returned Mixed(2,...) while the independently
written logical/raw expectation used Code3. Before any target execution, the
author confirmed Code3 as intended and corrected Source to Mixed(3,...). The
manual [tag2,Code3,...] oracle stayed unchanged. This was a packet review
correction before freeze, not a compiler failure or target-derived oracle repair.
Root reviewed all eight arrays, widths, static forecasts and fault selector.
