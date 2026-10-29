# Return compatibility before public admission

`legacy-return.vive` is accepted by the existing public S-OWNER-009 body route.
Its return list asserts live-role membership. The public ordinary success
contract remains `slot, first, second`, and the emitted body sets those words
to 1 and 2. Swapping names in that return list does not change positional output.

The isolated positional experiment at `e324a7c3` accepts the same bytes but
derives `slot, result_0, result_1` and moves second then first into those slots.
This source/contract comparison identifies a compatibility conflict. It is not
a new native execution result. The public loader has never been switched to
the experimental route, so the public behavior remains intact.

Do not select these two meanings based on whether an unrelated nested call or
literal happens to appear in the body. A harmless refactor must not silently
reorder output values. Do not repair the discrepancy by changing independent
expected results or relabeling the earlier qualification.

Before admission, compare an explicit declaration result frame, explicit named
result values, or a deliberately versioned migration. Any new spelling must
state stable word-result identity and order before visiting branch bodies,
preserve full-width provider words, and account for every remaining opaque duty.
Keep original role-membership returns unchanged unless an explicit migration is
adopted with its costs, diagnostics and complete compatibility controls.

Freeze tests for the exact legacy program, return-list permutations, insertion
of a custody-preserving call, changed provider formal order, newly returned
duties, inconsistent branch results, literal/provider-word mixtures and actual
native output order. The additional notation and teaching/repair costs must be
included in the next accounting. The earlier 42/103 result belongs to the
isolated unadmitted candidate; it cannot be presented as the final public cost.
