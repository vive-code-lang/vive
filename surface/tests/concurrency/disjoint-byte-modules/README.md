# Imported mutable task workers and parent reuse

This packet composes the existing S-TASK-002 connector through an explicit
public worker module. After awaiting the child, the parent may read the right
partition and write the first parent byte. No compiler permission changes.

REUSE.json preserves the original eight task contexts and native-only launch
denial. Exactly two tail-reached final-byte literals change for this explicit
postawait step. These are reused contexts, not eight new independent histories.
Scalar outcomes, sentinels, canaries and real thread counters stay unchanged.
The Reference, native host and Linux launch actor remain byte-identical.

Source and public API queries already admit. Full-flow qualification is pending.
