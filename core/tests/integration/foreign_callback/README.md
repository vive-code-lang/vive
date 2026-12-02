# Scoped callbacks from C

A C provider can drive a sequence of calls into a checked Vive worker. Bind
the provider in the module that owns the grant.

```vive
interface Visitor {
    fn line(edit self:Self, part:bytes) -> weight:word;
}

extern c noescape walk<C>(edit ctx:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>;
```

The first input is the state of the callback. It can be a nominal value or
a shared reference. A method call specializes on that input. The remaining
driver parameters have their ordinary scoped C representation. For example,
the generated provider header declares the equivalent of

```c
bool visit_lines(bool (*line)(void *, const uint8_t *, size_t, uint64_t *),
                 void *ctx, const uint8_t *data, size_t len, uint64_t *sum);
```

The [C provider](client.c) splits its input into lines and calls
`line(ctx, data + start, length, &weight)` for each one. The
[Vive closure](lines.vive) uses an editable row counter and a captured
limit. The [typed example](typed.vive) calls a named worker with a shared
context, a borrowed C record and a slice of words.

## Contract

Core checks the selected procedure, its input and output types, access to
the context, and its occupancy on success and refusal. The context must
survive both ordinary exits. A callback cannot return a loan to C. Fresh
outputs are staged and copied only on the promised exits. A fault stops
further execution of the callback in this invocation and propagates to the
Vive caller even if C reports success.

The provider is trusted. It must invoke the callback synchronously on the
calling thread, pass the original opaque pointer, honor the declared
layouts, lengths and exclusive access, and never unwind through the
boundary. It may invoke the callback zero or more times before returning.
It must not retain the callback, the context or any borrowed input.
The memory behind an argument handed to the callback must remain valid
until that invocation returns. An ordinary refusal returns `false` to C.
The driver decides whether to stop or continue.

Use `nativeC export-many --interface` with `--trust-foreign-module` for
the declaring file. Include the generated `.providers.h` and `.abi.h`
in the C client. A package records the grant under `[native].trust`.
The Reference interpreter does not execute C providers.

Build `vive`, `nativeC` and `packageCore`, then run
`python3 core/tests/integration/foreign_callback/check.py` from the root.
The test links the same client against direct C exports and a static package.

## Ownership at the provider boundary

Run `lake env lean --run tests/integration/foreign_callback/Ownership.lean`
from `core/` after building the library. This reads the actual checked
callback examples and the linked KV service. Its scripted provider supplies
OS responses and the choice to wait or proceed at a lock. The Reference
machine runs the Vive instructions.

[Provider.Step](../../../Vive/Core/Reference/Provider/Call.lean) extends
Reference at a prepared native call. With no provider it agrees with the
ordinary interpreter in both directions. A failed window preflight leaves
the caller, memory and provider state unchanged. If the provider itself
refuses, it can already have written permitted bytes. The original parent
view returns on both edges.

[Provider.certify](../../../Vive/Core/Reference/Provider/Boundary.lean)
checks each concrete C declaration and any synchronous callback body.
The [ownership proof](../../../Vive/Core/Reference/Provider/Environment.lean)
uses the host's typed staged outputs and the declaration's actual
`Foreign.exitWrites`. It composes over nested calls and any number of ordinary
callback returns. It accounts for edits to an owned receiver, exact retention
of a referenced receiver, and [whole-buffer transfer](../../../Vive/Core/Reference/Provider/Transport.lean).
When only the receiver can carry owning storage into a callback,
[resource accounting](../../../Vive/Core/Reference/Provider/CallbackAssets.lean)
also follows its allocations and releases. The model accounts for the
consumed receiver on a callback fault. An ordinary refusal can return
an edited receiver, as the test with an owned buffer demonstrates.
The [worker rule](../../../Vive/Core/Reference/Provider/Worker.lean) also bounds
byte edits to the entry permissions of a worker with fresh scalar outputs.
A declared [effect](../../../Vive/Core/Reference/Provider/Observation.lean)
names the handle and mode from the prepared arguments, or the fresh handle
from a successful creation.

## Journal writes before acknowledgement

The [control-flow proof](../../../Vive/Core/Reference/Provider/Requires.lean)
checks that reaching the call to `acknowledge` in `journal.execute` requires
a successful `vv_os_sync`. This applies even if execution later faults or
never returns. The [scheduler projection](../../../Vive/Core/Reference/Provider/Requires/Scope.lean)
starts when the invocation enters a selected worker and records its provider
replies through nested calls. Waiting, earlier invocations and activity in
sibling workers contribute no replies. The selected worker must stay active
without forking or returning from that invocation during the observed interval.

[Journal.scheduled](../../../Vive/Examples/DurableKV/Journal.lean)
also proves which descriptor was synced and how much the provider reported
writing. The reader `Vive.Examples.DurableKV.journal?` resolves the linked targets and
matches four checked bodies against the proved control flows. It requires
the write and sync leaves to have the specified external symbols.
`Vive.Examples.DurableKV.guardsAck` checks every incoming edge and the operands at each
acknowledgement. These are optional proof readers. A change to a matched
body can require a new proof even when the new program is correct.

For a packet whose length fits in a word, the host must report a count no
larger than the offered view on every successful write. The
[loop proof](../../../Vive/Examples/DurableKV/Loop.lean)
then shows that each write in a successful commit took the remaining
suffix, succeeded and reported a positive count. The counts sum to the
original view length. Sync follows those writes and succeeds on the file
descriptor projected from the store passed to acknowledgement. An empty
view needs no writes. This result covers the requested ranges and reported
counts. It says nothing about the bytes actually stored on disk.

The test redirects commit refusal to acknowledgement and separately makes
sync read the wrong field. Both changes invalidate the corresponding proofs.
It also replays short writes, sync refusal, a write refusal after a prefix
and a successful write reporting zero bytes.

## Shared buffers across workers

[Shared.balanced](../../../Vive/Core/Reference/Provider/Shared.lean) covers
every successful prefix of a certified hosted schedule. It counts owners,
opaque tokens and storage capacity across the running workers, suspended
callers, returned frames, external cells and released values. The starting
memory must fund the live capacity. Hosts must satisfy their typed ABI
obligations. Each changed owning buffer must belong to a recognized
single-buffer transfer.

The [model](../../../Vive/Core/Reference/Provider/Shared/Model.lean)
recognizes the lock's declared effects and actual word handle. Creation
stores a complete typed buffer. Acquisition hands it to a worker. Nobody
can acquire or close that cell again until release returns a buffer of the
same type. Closing returns the current buffer. A refusal transfers nothing.
While the cell is held, its bitwise copy in the native mutex struct carries
no custody. The ledger records the worker's physical input and output, even
when the worker edits its contents. At each handle the initial resident
followed by the supplied buffers equals the sequence of retrieved buffers
followed by the final resident.

The modeled provider follows these rules by construction. The combined
test uses the scheduled KV workers, allows both nested launches, only the
outer launch, or neither, and refuses packet allocation. A separate PUT
exercises waiting, release, closure and sync refusal. Both borrowed packet
views share a region with sentinel bytes outside their permitted ranges.

These proofs depend on the declared ownership, byte access and callback
obligations of each host. They do not verify C, the OS, external resource
uniqueness, durability, or callback fault propagation. The native test
above exercises the fault path separately.
