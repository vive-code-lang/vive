# Settle, recycle and close

This next independent control moves useful lifecycle work into one private
caller. It starts with a late acknowledgement duty and an already decoded
receipt. A stale receipt must be consumed while the original duty returns on
refusal. A matching receipt settles the duty, then the caller attempts reuse:
success explicitly closes the new ready identity and returns one; exhaustion
retires the identity and returns zero. Neither successful path retains an owner.

The three internal calls still fit two complete external exits. This differs
from immediately composing target completion with acknowledgement: target
refusal would return `Read<Both>`, while late refusal returns `LateAck`, so those
paths cannot share one ordinary error contract by erasing their live sets.

`cases.json` freezes observable results before implementation. The scripted
driver will mint receipts in the provider's defining module, prepare/release
backing, retry a stale acknowledgement with a fresh receipt and inspect two
returned words. It must not recycle or close the identity after the client;
those responsibilities belong to the client under test. Literal expectations,
real allocation refusal and wrong-policy controls remain independent of emitted
code. Existing split/body receivers and their stronger generation observations
remain unchanged and separately qualified.

No new Surface spelling or nested-call admission follows from this corpus.
First qualify the hand-Core client, its source refusals and independent runtime
receiver. Then compare a complete nested-continuation plan against an explicit
multi-alternative design, keeping all roles and source/context costs visible.
The paid authoring cohort stays stopped.
