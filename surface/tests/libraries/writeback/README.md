# Scalar argument writeback isolation

These are postimplementation holdouts for the existing S-LIBRARY-001 value
contract. The source and literal expectations are frozen before their replay
harness; they do not establish a new language feature or a native proof.

A Core helper intentionally shifts its input in place. Surface must retain its
caller value on both ordinary exits while returning the helper's new payload.
A second helper writes two formals passed the same Surface local; distinct
argument snapshots must preserve the independent values. A nested Surface helper
assigns its own parameter before calling Core, without modifying its caller.

The 32 literal cases include input-domain failures, an invalid Core result after
a write, a private-helper arithmetic trap and upper-word transport values. A
separate direct Core witness must expose writeback on success and refusal. This
prevents interpreting Surface isolation as a change to Core semantics. An
admitted wrong-code variant will bypass one snapshot, and a second variant will
alias two writing Core formals; the first must disagree with the oracle and the
second must fail Core admission.

The existing 176-case word-library oracle remains unchanged. General borrowed
`view`/`edit` admission, mutable references, resources, native faults and external
side-effect rollback are outside this fixture. The current scalar bridge accepts
writing Core formals because it supplies value copies; it does not classify them
as read-only. Runtime/native replay is pending.
