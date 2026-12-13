# Fresh provider contracts and argument order

This record describes pre-1.0 source. See [ordered results and replay](../../../README.md#bind-ordered-results) for current instructions.

Changing an external provider can invalidate generated code even when all slot
types still match. This holdout changes one provider file in place and swaps two
word-output formals without changing their semantic names or assigned values.
The Surface client returns `first:left, second:right` on either helper outcome.

Expectations were frozen at `23602d93`, before the receiver. Matching source and
Core tools at `6cb751de` produced these independent observations:

| Case | Reference words | Native words at O0, O2 and fatal ASan/UBSan |
| --- | --- | --- |
| Original provider, fresh emission | `[7, 11]` | `[7, 11]` |
| Reordered provider, deliberately stale emitted unit | `[11, 7]` | `[11, 7]` |
| Reordered provider, fresh query and emission | `[7, 11]` | `[7, 11]` |
| Reordered provider, helper refusal | `[7, 11]` | `[7, 11]` |
| Initial operation refusal | no outputs | unchanged sentinels `[17, 29]` |

Every complete Core graph passed admission, including the stale wrong-value
control. Thus, admission alone does not bind positional calls to an earlier
provider meaning. The fresh module path regenerates from actual formal order;
named result fields remain canonical. The checked query excludes `fixture_ready`
and `decode_ack`, and attempts to call either private issuer reject as
`S_TREE_BIND` through the module loader.

The [raw report](../../../../../../../docs/spec/results/surface-provider-order.json)
retains 4 Reference/12 native fresh observations, the 1/3 stale observations,
every query/check/compiler command and both private-call refusals. Its validator
rejects omitted queries, widened query scope, relabeled stale emission, changed
values or refusal outputs, omitted native runs and claims of public admission.

The required integration behavior is **fresh provider query → fresh emission →
Core admission → independent behavior checks**. Do not reuse emitted units across
provider edits based only on matching types, a source-only client revision or an
old context response. Dependency-bound build caching is still separate work;
this experiment does not implement such a cache or close a race with concurrent
external edits. Provider implementation changes can preserve the whole signature
while changing behavior, as the earlier stale-event controls already establish.

This is an internal `modules.load(experimental_nested=True)` qualification, not
normal public CLI admission, a physical I/O adapter or a general ABI proof. The
test-only issuer and scalar observer remain inside an isolated copied provider.
