# Write progress and terminal custody

Status: design constraints for the bounded [buffered-writer control](../../surface/tests/resources/buffered-writer/CONTRACT.md), not an implemented I/O runtime. This extends the [operation-contract study](async-operation-contracts.md) across Core, Surface and adapters. Source reviewed: Linux man-pages 6.19, accessed 2026-11-15. The Open Group pages returned HTTP 403; the primary Linux manual was read directly.

The [first bounded qualification](../../surface/tests/resources/buffered-writer/QUALIFIED.json) passes eight histories through existing checked transitions. Its native observer sees actual data/events; the scripted model observes public scores only. The separately [qualified known-prefix control](../../surface/tests/resources/buffered-writer/prefix/README.md)
now observes explicit actual count1, the retained suffix, suffix-only retry and
irreversible already-written bytes. It keeps Source unchanged and catches
same-score duplicate replay. These scripted stop signals are not an OS errno or
evidence of arbitrary kernel short/unknown writes; the remaining policies below
stay open.

A successful write can transfer only a prefix; a subsequent call may fail. It also does not establish durable storage. An adapter therefore needs a progress contract as well as an owner. [write(2)](https://man7.org/linux/man-pages/man2/write.2.html)

Closing a stdio stream consumes it on either returned outcome: calling it again is invalid after an error too. Flushing only moves userspace buffers through the underlying write function; it does not establish disk durability. [fclose(3)](https://man7.org/linux/man-pages/man3/fclose.3.html), [fflush(3)](https://man7.org/linux/man-pages/man3/fflush.3.html)

Our inference is that a general flush error cannot imply an unchanged sink or a safely replayable full buffer. Physical occupancy alone also cannot distinguish these policies:

| Outcome | Required information and responsibility |
| --- | --- |
| Refused before submission | Same owner and complete pending data; no external progress |
| Known prefix transferred | Same underlying owner, exact acknowledged prefix and remaining suffix; retry only the suffix |
| Uncertain progress | An explicit recovery/settlement obligation; do not silently replay the complete buffer |
| Queue empty | No pending application bytes; no inferred fsync or crash durability |
| Terminal consumed with error | Preserve the error cause; forbid another close of that consumed instance |

The first control deliberately selects a two-byte application queue and **scripted refusal before any write**. Flush success returns Clean; refusal returns Dirty with the same identity and bytes. Dirty abort explicitly discards its application queue and closes the descriptor without flushing it. The native adapter must use descriptor writes rather than a stdio buffer that could flush during abort. Real short/zero/error writes are outside this first ordinary-outcome contract: the harness must report them as unsupported failures, never relabel them as zero-progress refusals. This exclusion is a qualification limit, not Vive's proposed general I/O error policy.

Source uses existing opaque resource transitions and explicit outcome matching. Acquisition and queue errors must retain their own causes; an untested ordinary branch is not a reason to turn a recoverable error into a trap. The private Report can add Open, Queue and QueueClose alternatives without changing the eight original histories or selecting a public compound ABI. A separate scalar transport oracle preserves error-zero presence through explicit tags.

S1 freezes identity, queue, sink, discard, terminal and event histories. S5 first checks the scripted provider and Source/Core custody, then independently observes real-file bytes and native events. Subsequent additive histories must cover acquisition/queue refusal, positive progress, exhausted retry and uncertainty before those broader policies are admitted. S6 may measure cleanup representation and code size after matching behavior. Source type checking does not prove a foreign provider tells the truth, establish crash recovery or turn these finite controls into a native theorem. SSH and the other resource profiles retain their separate contracts.
