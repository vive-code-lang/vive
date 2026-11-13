# Focused harness review

The frozen missing-provider R02 forecast is `S_LIBRARY`. The first implemented
run reaches the existing `S_UNSUPPORTED` barrier instead; the maintained
regression adopts that diagnostic only. No Source admission or provider authority
is granted, and the original CASES remains unchanged.

The original authority test used `count_iteration.preflight` on a count-free
fixture. That helper returns `None` without enforcing original byte-module facts.
The test now invokes `byte_calls.preflight` on actual parsed module tuples and
current groups, requiring `S_VIEW` for each missing original public/import/
projection fact. Linked missing/stale partitions remain independently rejected
by `Checked`. No compiler behavior was changed for the test.

This also corrects the earlier module receiver. Its previously reported reviewed
normal/optimized green result was false: both retained logs show one failure and
one error. A later successful shell command masked the unittest exit status.
The author withdraws that claim and records new test process return codes
individually. The first forwarding failure log and all initial forecasts remain
retained; no runtime or API oracle changes follow from this harness correction.

`ADOPTION.json` explicitly promotes exact historical module N10 under the new
static mutable-forwarding contract. The parent CASES and original Source remain
unchanged; static declarations still have no body-editor authority.

The adjacent original readonly-forwarding N12 changes the imported public whole
function from `view` to `edit`. Its complete exact files, original `S_FORWARD`
forecast and previously reviewed `S_VIEW` refusal are preserved separately in
`ADOPTION.json`. The selected mutable forwarding gate now admits this exact
program with an independently specified mutable API and inherited edit mode.
This is a Source-only adoption into the mutable profile, not a changed
pure-readonly profile or new runtime evidence. All other old refusal cases,
including N13 take mode, remain enforced.
