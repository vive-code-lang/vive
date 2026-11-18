# Call-scoped vector reads

The same application has two explicit vendored libraries. The bounded control
counts at most two resident words by pop/restore. The candidate calls existing
checked vector_len through one immutable resource view. This control is a fixture
witness, not a proposed general length implementation or performance baseline.

CASES.json fixes six independent empty, mutation, append and split histories.
A separate direct Count0 payload guard case must trap after reading length one,
retain raw output sentinels and release the live allocation. Both library
versions restore or retain the original vector before the failing guard.

The new observer records actual allocation/free callbacks and raw outputs. It
does not simulate the application. NULL-free events are distinguished from freed
backing blocks; logical custody is not an allocator count. Original growth and
shrink observers and their earlier packets remain unchanged.

The real length provider always succeeds. Runtime refusal is unexercised;
both declared continuations must still close the loan under Core admission.
No capacity, indexing, escaping borrow, generic element, native owning entry,
size, speed or whole-agent token result follows from this finite packet.

Sources, literal cases and observer are frozen before execution. INPUTS.json
records their hashes and the original production module and observer origins.
Actual results and exact tool/source pins belong in QUALIFIED.md after execution.
