# Informed nested-record limits

These controls are separate from the original nested-record freeze. A four-level
copy/helper/projection Source explicitly reuses the B02 value. A compact record
DAG expands to 512 scalar leaves, exceeding the current 256 generated-slot budget;
checking or either emitter must return S_LIMIT before oversized expansion.

Neither control establishes a permanent language nesting ceiling. The Source/emission controls now pass; the four-level Source separately passes
2 Reference/4 native observations across both call strategies and O0/O2. Existing source and producer budgets apply;
no new runtime oracle, allocation result or performance claim is introduced.
