# Lexical resident word loans

S-LOAN-001 is a bounded Source-to-Core borrowing mechanism. Read the
[paired rule](../../surface/spec/SPEC.md#s-loan-001) and
[actual qualification](../../surface/tests/resources/resident-word-loans/QUALIFIED.md)
for supported scope and measured status. This note explains the design; it is not
additional permission or proof.

## A resident is neither an ordinary owner nor pending work

The private raw Cell denotes one word resident in an existing Vector. It cannot
have independent reclamation or escape the lexical lifetime of its original
parent. A separate registered producer role/plan preserves that distinction.
Treating every unfinalized resource as this loan would weaken pending/terminal
and module contracts, so those classifiers remain unchanged.

The checked producer relates the resident reference to an adapter over the exact
parent. Source additionally records the parent DutyId and exact call/binder site.
These facts route permission to one direct matched fallthrough arm. Equal type
spellings or shared physical carriers do not identify interchangeable duties.
The role/certificate is an implementation boundary, not an unforgeable proof;
complete emitted Core must check the actual references and custody.

## Two scoped references, one ordering

A successful producer leaves the word resident and its parent adapter live.
The arm may copy the word into explicit numeric domains, repeat reads, branch on
scalar data or execute selected range guards. Copies survive later replacement;
the resident itself cannot be stored, passed, returned or copied as a descriptor.
Normal closure drops resident then adapter before the parent can mutate. A trap
must first perform those drops, then run the original parent cleanup. Producer
Err has no resident and closes only the adapter before ordinary Err-arm control.

## Implemented slice versus deferred architecture

The rule targets a standalone local finalized Vector family, private raw Cell and
private explicit vector_get[word]. Live Ok arms fall through and exclude loops,
control transfers, propagation, using, tasks, acquisition, nested loans and
resource calls. That is the selected first contract, not a general lifetime
system. Broader imported/public loan contracts, helper arguments/returns, nested
or loop-carried residents, owning elements and iterators require new independent
origin/escape/control-flow contracts before implementation. Existing grammar alone
does not grant any of them.

## Evidence limits

The frozen eight-case packet compares copied-word controls with resident reads,
inside/after-arm guards, normal refusal and later mutation. Actual Core controls
and refusals test modeled loan ordering separately from native output/free/live
observations. O0/O2 precedes the separate sanitizer stage. A sanitizer failure or
missing tool remains a failure, never a skip. These finite receipts do not certify
general lifetimes, every host/foreign alias, native refinement, deployment parity,
performance or whole-agent token gains. Production status comes from the guide,
not from this architecture note or a planned command count.
