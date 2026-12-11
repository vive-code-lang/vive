# Scoped callbacks from C

[`score`](lines.vive) passes a Vive closure to the [C line scanner](client.c). C finds each line and lends its bytes back to the closure, which counts rows and returns the line length multiplied by the row number. C sums the weights. When C returns, `score` adds the final row count from the closure's edited state.

In [rounding.vive](rounding.vive), the provider sets upward rounding.
The generic callback selects `rounded` through `Writer` and rounds the
first number up. The caller resumes with nearest-even rounding for the
second number. A callback refusal or fault preserves the first write and
the exception flags raised so far.

The [admission proof](../../../../proofs/lean/ViveProofs/Packages/Environment.lean)
covers every concrete call path from the selected callback. The C
provider and the native code that saves and restores controls remain
trusted. The client checks their behavior at runtime.

## Run the native client

From the repository root, use the [Core toolchain](../../../README.md#try-it), Python 3.11+, C11 and C++20 compilers (`CC` and `CXX`) and `ar`.

```sh
./dev build vive nativeC packageCore
python3 core/tests/integration/foreign_callback/check.py
```

The [runner](check.py) links the same C client against direct exports and a static package. It checks grant and declaration errors and exercises these paths.

| Call | What the client observes |
| --- | --- |
| `score` on `a\nbb\nccc` with limit 3 | The weights are 1, 4 and 9. The final row count is 3, so the result is 17. |
| Same input with limit 2 | The third callback refuses. Both its output and the caller's final output retain their previous values. |
| `score` on empty input | C makes zero callbacks. The result is 0. |
| `cancel` on nonempty input | The callback faults. The fault propagates past the caller's ordinary refusal handler and leaves the output untouched. |
| [`weighted`](typed.vive) with bias 21 | C lends a record with key 7 and a slice whose first weight is 3. The named callback computes 21 + 7 × 3 = 42. |
| [`distance`](typed.vive) with key 21 | A direct call passes 0 and C passes 1 to the same private function. The results differ by 1. |
| [`high_bits`](typed.vive) on eight bytes | The direct caller keeps only the low byte. C observes bit 63 and can lend a shorter line, which must refuse without publishing a result. |

Success prints `Scoped callback, repeated edits, refusal, fault and borrowed typed C payloads passed`. Run `./dev check source` for the surrounding source-form suite.

## Contract

Even a private procedure can receive arbitrary inputs from a C callback. The compiler treats the callback as an [entry point](../../../Vive/Core/Optimize/Entries.lean) when it specializes arguments, checks access bounds or determines which result bits are needed.

The `via` clause binds a C driver to a checked callback target. In the [line scanner declaration](lines.vive), the first input is the editable callback state.

```vive
interface Visitor {
    fn line(edit self:Self, part:bytes) -> weight:word;
}

extern c noescape walk<C>(edit visitor:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>;
```

The provider header replaces `visitor` with a typed function pointer and an opaque context pointer. The remaining inputs use the [scoped C ABI](../../../spec/SPEC.md#vc-013).

```c
bool visit_lines(bool (*line)(void *, const uint8_t *, size_t, uint64_t *),
                 void *ctx, const uint8_t *data, size_t len, uint64_t *sum);
```

Core checks the target's signature, its access to the receiver and whether the receiver stays live on success and refusal. The receiver can be a nominal value or a shared reference. Callbacks cannot return a loan to C. The wrapper stages fresh outputs and publishes only the values promised on the selected exit. An ordinary refusal returns `false` to C, which may stop or continue. A fault stops later calls on that context and propagates to Vive even if C reports success.

The same line scanner can carry two borrowed inputs in its opaque context.
In `via add_weight(weights, dst)`, the callback gets the original weights
and editable tally for each line. The driver passes its trailing `lines`
input to C. The native runner links the declaration directly and imports
it from a package archive. A short weights array makes the third call
refuse after the first two have updated the tally. [Weighted scanner](loans.vive)

For this scanner, `renderedCallbacks` checks the [C adapter](../../../Vive/C/Callback/Adapter.lean),
including the types and order of context fields, their initializers and their
use at the worker call. It checks word publication on success and refusal.
The [Reference relation](../../../Vive/Core/Reference/Provider/Callback.lean)
requires the original views at both entry and return. A separate
[retention proof](../../../Vive/Compiler/Rendered/Callbacks/Captures.lean)
derives the return condition from typed entry with those views and the
checked handler graph. It gives no credit for forwarding a protected
descriptor to a native callee. The C dialogue still assumes the worker
supplies its reported result and the host respects the loan.

C must pass the original `ctx`, invoke the callback synchronously on the calling thread and keep each borrowed argument valid until the callback returns. It must respect layouts, lengths and exclusive access, release all borrowed pointers by the end of the call and return without unwinding. The [native runner](check.py) uses `nativeC export-many --interface` with `--trust-foreign-module` for the declaring file. The client includes its `.providers.h` and `.abi.h`. A package records the grant under `[native].trust`.

## Lend a native object without moving it

The [C++ provider](lens.cc) constructs a noncopyable window on its stack. It
binds a method with `vive::borrowed::callback` and lends a `ref<Lens>` to the
[checked callback](lens.vive). The method returns a shared slice of the
window's storage tied to its receiver with `@self`. A `via` callback cannot
return that slice to its provider. The same module grant and `noescape`
contract apply to both linked and inline callers.

Acquisition can refuse before the window is live. Once acquired, the window
stays at its original address until the callback returns. The C++ destructor
runs on success, refusal and a nested Vive fault. The enclosing Vive procedure
can handle an ordinary refusal. A fault propagates past that handler.

## Lend mutable objects to a callback

The [C provider](edits.c) lends a running sum with `edit sum:Cell` and an
array with `edit cells:mutview<Cell>` to [the callback](lens.vive). It passes
the address of the sum, the first array element and the number of elements.
The third argument, `delta:Cell`, passes by value. Keep the lent storage live,
initialized and disjoint from all other inputs and outputs until the callback
returns. Edits are visible even when the callback refuses. A fresh result
promised only on success stays untouched on refusal.

## Proofs for the compiled line clients

The Lean fixture certifies both line clients using the source, the complete public C export and the supplied `visit_lines` definition. The proof checks the enclosing client, the trampoline, the closure worker and the actual branches and assignments in the scan. [Certificate reader](../../../Vive/Compiler/Rendered/Callbacks/Lines.lean)

* `Measure.equivalent` proves that the reference execution and the parsed C program return the same weighted sum plus the final row count for every admitted, backed input. The first oversized line stops the scan and preserves the caller's output. [Score theorem](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Client/Score.lean)
* `Cancel.equivalent` proves that empty input publishes zero. On nonempty input the first callback faults, the source retains its diagnostic, and the C export returns false with the original heap. An ordinary provider refusal would reach the caller's fallback. [Cancel theorem](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Client/Cancel.lean)
* The callback journal identifies each invocation's original allocation, offset and length, including the address of an empty line. After a fault, further requests from the host cannot reenter the handler or publish a result. [Scan correspondence](../../../Vive/C/Callback/Lines/Simulation.lean), [fault propagation](../../../Vive/C/Callback/Dialogue.lean)

The public proof checks the address guards against the supplied runtime header and follows the successful result through all eight bytes of its destination. It assumes valid C objects, synchronous scoped calls, 64-bit addresses and extents, and that the linked definitions, C toolchain and runtime implement the parsed C operations. [Public call and publication](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Client/Public.lean)

## Proofs for borrowed records and slices

In `weighted`, the provider passes a pointer to the weights and a count.
The trampoline passes a slice descriptor by value to the worker. Both
refer to the same array. The [reader](../../../Vive/C/Callback/Borrowed/Layout.lean)
checks both signatures.

`Weighted.equivalent` reads the two member initializers, the weight array, the count and the callback call from the supplied `call_weigh` definition. It proves that the checked Vive client and its C export return the bias plus the row key times the first weight, modulo 2⁶⁴. A zero count makes the callback refuse before it reads an element. Here the host supplies key 7 and first weight 3, so the result is the bias plus 21. [Weighted theorem](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Borrowed/Weighted.lean)

`Image.equivalent` also covers providers that choose each callback from earlier replies. The source and C executions agree on the complete callback history and the host’s final result. The proof models each reference by the field the worker reads and each slice by its original array, offset and extent. The host supplies live, initialized and stable borrowed objects for the duration of each call. [Dialogue theorem](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Borrowed/Transcript.lean)

For `visit_one`, each call of the generic `read` handler returns the shared cell’s value. The provider chooses the final word. The public wrapper checks the input object's alignment and its separation from the output before it invokes the provider. [Generic source](../objects/generic.vive), [public theorem](../../../../proofs/lean/ViveProofs/Protocols/Callbacks/Borrowed/Read.lean)

## Ownership at the provider boundary

The [Lean fixture](Ownership.lean) runs the checked callback examples and the linked [key-value service](../../../../examples/durable-kv/README.md) in the reference interpreter. A scripted provider supplies OS responses and lock decisions. From the repository root, run `./dev check host` to build its proof dependencies and run the fixture with the host clients. The `host` and `formal` suites share the compiled fixture. To run it alone, use `./dev check host --match Ownership.lean` or run the executable from `core/`.

```sh
lake exe callbackOwnership
```

[`Provider.Step`](../../../Vive/Core/Reference/Provider/Call.lean) extends reference execution at a prepared native call. With no provider, it agrees with ordinary execution in both directions. A window that fails its bounds check prevents the provider call and leaves memory and provider state intact. Once the provider runs, its permitted edits can survive refusal. The caller recovers its parent view on either ordinary exit.

| Question | What the model establishes |
| --- | --- |
| Which values does the caller recover? | [`Provider.certify`](../../../Vive/Core/Reference/Provider/Boundary.lean) checks the declaration and any callback body. The [ownership proof](../../../Vive/Core/Reference/Provider/Environment.lean) follows typed outputs and `Foreign.exitWrites` through nested calls and repeated callbacks, including an edited owned receiver, a retained referenced receiver and [whole-buffer transfers](../../../Vive/Core/Reference/Provider/Transport.lean). |
| What happens to storage held by the callback? | When the receiver is the only input that can own storage, [resource accounting](../../../Vive/Core/Reference/Provider/CallbackAssets.lean) follows its allocations and releases. Refusal can return an edited receiver. The model accounts for a consumed receiver on fault. |
| Which bytes and handles can the worker affect? | For a worker with fresh scalar outputs, the [worker rule](../../../Vive/Core/Reference/Provider/Worker.lean) bounds byte edits by the permissions granted at entry. Each [effect](../../../Vive/Core/Reference/Provider/Observation.lean) names a handle and mode from the prepared inputs or a handle from a successful creation. |

## Journal writes before acknowledgement

In the [KV journal](../../../../examples/durable-kv/journal/journal.vive), reaching `acknowledge` in `journal.execute` requires a successful `vv_os_sync`, even if execution later faults or runs indefinitely. The [control-flow proof](../../../Vive/Core/Reference/Provider/Requires.lean) uses the [scheduler projection](../../../Vive/Core/Reference/Provider/Requires/Scope.lean) of the selected invocation. This projection includes provider replies from nested calls. It excludes waits, earlier invocations and sibling workers. The selected worker must remain active without forking or returning during the observed interval.

For a packet whose length fits in a word, assume each successful write reports at most the offered length. The [loop proof](../../../Vive/Examples/DurableKV/Loop.lean) shows that every write in a successful commit takes the remaining suffix and reports a positive count. The counts sum to the packet length. An empty packet needs zero writes. [`Journal.scheduled`](../../../Vive/Examples/DurableKV/Journal.lean) ties the subsequent successful sync to the descriptor of the store passed to acknowledgement. The result covers requested ranges, reported counts and the sync reply. Physical persistence depends on the storage provider and filesystem.

The optional `Vive.Examples.DurableKV.journal?` proof reader resolves linked targets, matches four checked bodies to the proved control flows and checks the external write and sync symbols. `Vive.Examples.DurableKV.guardsAck` checks incoming edges and operands at each acknowledgement. A change to a matched body may require a new proof. The fixture redirects commit refusal to acknowledgement and changes the field supplied to sync in separate graphs. Both fail certification. It also replays short writes, sync refusal, write refusal after a prefix and a successful write reporting zero bytes.

## Shared buffers across workers

The [lock model](../../../Vive/Core/Reference/Provider/Shared/Model.lean) follows the handle named by each declared effect. Creation stores a typed buffer in the cell. Acquisition transfers it to a worker and prevents another acquisition or close while the worker holds it. Release transfers a buffer of the same type back to the cell, including any edits. Close returns the current buffer. A refusal transfers nothing. While the worker holds the buffer, the bitwise copy in the native mutex carries no ownership.

[`Shared.balanced`](../../../Vive/Core/Reference/Provider/Shared.lean) accounts for owners, opaque tokens and capacity after every successful prefix of a certified hosted schedule. It includes running workers, suspended callers, returned frames, external cells and released values. For each handle, the initial resident followed by the supplied buffers equals the retrieved buffers followed by the final resident. The starting memory must fund the live capacity, the host must meet its typed ABI obligations, and each changed owning buffer must participate in a recognized single-buffer transfer.

The fixture schedules KV workers with both nested launches, only the outer launch, or neither. It also refuses packet allocation. A separate PUT exercises waiting, release, close and sync refusal with two borrowed views in one region and sentinel bytes outside their ranges. These results assume the host respects ownership, byte access and callback lifetimes. The shared-buffer proof relies on the host for OS effects, external resource identity and durability. The synchronous callback proof accounts for the current receiver and the other live values in the caller when a callback faults. [Fault accounting](../../../Vive/Core/Reference/Provider/Synchronous/Balance.lean)
