# Bool payloads and calls without inputs

**Frozen internal qualification plan; execution unrun.** Numeric arities and
their admitted wrong translations pass at their own [recorded pins](../arities/README.md).
This adds no normal Surface admission or new syntax. Core and paired specs need
no change: their existing word-call boundary carries these finite controls.

## Contract

Bool occupies one transport word and accepts exactly zero or one. Two and the
largest word are invalid, not truthy values to normalize. Every active selected
field must satisfy its contract even when the entire outcome is ignored. Fields
outside the selected alternative are inactive and source output padding is zero.
Mixed numeric/Bool fields keep their exact declared order and domain guards.
Core success selects `Ok`, independent of source declaration-order tags.

A prototype with no inputs has an empty argument list and no invented unit or
dummy word. Its wrapper, Reference call and native ABI must all have zero input
words. A deterministic provider may still return ordinary refusal or an invalid
payload. Ignoring its result cannot skip the call or its payload checks.

Input-bearing providers may consume/change their private words. The source
consumer that ignores the result returns its original first input word. The
zero-input consumer instead returns seven after the call passes all guards.
A scalar trap publishes no host output and leaves distinct sentinels untouched.

## Frozen evidence matrix

[cases.json](cases.json) contains literal observations prepared before fixtures
or receiver implementation. Its 48 input-bearing modules cover all eleven
one-to-three-field Bool/numeric patterns containing a Bool, reversed error
patterns, both source tag orders, separate/shared exit slots and empty opposite
alternatives. Each selectable active field receives valid bounds, two, the
maximum word and numeric neighbors; unused selectors preserve valid constants.
Invalid mode/selector entry words trap. Raw input spans the full word domain.

Twenty-two zero-input modules cover both tag orders for empty success/refusal,
false success, true refusal, noncanonical success/refusal, mixed payloads and an
invalid middle Bool. Four of these have no input or payload words on either
exit, so only the source tag distinguishes success/refusal. These are deterministic separate providers, not repeated
observations of a single call with imaginary arguments.

All 70 modules run return/ignore consumers with ordinary/temporary/lazy storage
and inline/shared calls, plus 70 separately authored manual Core controls.
The literal corpus records exact planned counts. Require actual provider and
wrapper admission, Reference and native O0/O2/fatal ASan/UBSan. Preserve normal
CLI refusals and absence of generated normal outputs. Recheck selected batched
Reference cases through the established one-file route. Native observers contain
no expected answers and require the exact input arity.

Before accepting the gate, Core must also admit deliberately changed programs
that remove a Bool guard, normalize a noncanonical Bool, skip an ignored invalid
zero-input call or invent a payload on an empty exit. The unchanged literal
oracle must detect each behavior. Retain actual commands, original/changed Core,
APIs/maps and observations, with independent evidence-corruption checks.

This is a bounded extension, not every pair of arbitrary Bool/numeric patterns,
stateful providers, effects/resources, recursion or general empty-input purity.
Normal word/byte admission still needs a separate reviewed contract, malformed
declarations, stale-provider/tool/edit cases and host publication controls.
