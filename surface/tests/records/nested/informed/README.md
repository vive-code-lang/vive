# Informed nested-record limits

These controls are separate from the original nested-record freeze. A four-level
copy/helper/projection Source explicitly reuses the B02 value. A compact record
DAG expands to 512 scalar leaves, exceeding the current 256 generated-slot budget;
checking or either emitter must return S_LIMIT before oversized expansion.

Neither control establishes a permanent language nesting ceiling. All execution
is UNRUN at this input checkpoint. Existing source and producer budgets apply;
no new runtime oracle, allocation result or performance claim is introduced.
