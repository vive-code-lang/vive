# Cancellation after an observable submission

A close operation can send a request and return `Pending` in the same poll. If cancellation drops the future and starts close again, a peer can receive the request twice. This example keeps the submitted operation and transfers its remaining work to a cleanup owner. [Rust Future](https://doc.rust-lang.org/std/future/trait.Future.html)

## Follow the handoff at the socket

Install the [pinned Lean toolchain](../../../README.md#try-it). From `core/`, run `lake build vive nativeC`. Run the model with the pinned Lean toolchain. The [native replay](check_native.py) needs Linux, a Rust compiler supporting edition 2024, Clang 18 and GCC 13 with ASan/UBSan. It builds both the Rust control and the generated worker.

```sh
study=design/protocol-obligations/pending-close
out=$(mktemp -d)
lake env lean "$study/PendingClose.lean"
python3 "$study/check_native.py" --out "$out"
```

For each C profile, expect `eight handoffs and the two-endpoint control matched`. In `$out/commands.jsonl`, the `rust-control` run includes `restart AfterPending submissions=2 releases=1`. The native worker transfers the pending ticket to cleanup and the peer sees one submission. The last command checks that an early release is rejected. The [source resource rules](../../../std/resource.md) describe what the checker enforces at the call. The [phase studies](../README.md) cover other handoffs.

## The library protocol

| Phase | Operation | Next phase |
| --- | --- | --- |
| Live | Submit this ticket | Pending |
| Pending | Observe the answer | Answered, with success or error |
| Answered | Obtain cleanup's permission for this holder | ReleaseReady |
| ReleaseReady | Release the holder | Released, retaining the answer |
| Released | Publish completion | One receipt with that answer |

The existing Core task machine treats an absent response as a step that preserves the current program and external state. To describe the first effectful Rust poll, the adapter records submission and advances to Pending before waiting for an answer. Cancellation transfers the program at its current phase. Recovery from Pending observes the original ticket. Recovery from Answered still needs permission. Recovery after permission still owes the separate release. The library checker rejects both restarting from Pending and releasing directly from Answered.

`schedules` instantiates the existing `TaskProtocol.all_schedules` theorem with one transferable obligation. For every finite event list starting in its handoff world, the external history contains at most one submission. Its terminal history is empty, contains permission alone, or contains permission followed by release of that same ticket. A finished task has one receipt with the observed result and the complete history. A task still owned by cleanup has no receipt. The provider appends on every call, so duplicate and out-of-order events would be observable. The proof evaluates cancellation while waiting, after either answer, and after permission but before release. [Lean proof](PendingClose.lean)

## The socket witness

A Rust worker and a cleanup owner transfer either the same pinned future or its completed holder through a typed channel. One Unix datagram carries the submission. Consuming the holder sends a different datagram that represents terminal release. The peer supplies the answer and observes both effect counts. [Rust witness](socket_future.rs)

| Handoff | State handed to cleanup |
| --- | --- |
| Before the first poll | The future has performed no I/O. |
| After the first pending poll | The peer has received the ticket. |
| After the reply arrives | The old worker was woken. Cleanup immediately polls the transferred future and reads the answer. |
| After the worker reads the reply | Cleanup receives the answered holder and releases it. |

All four placements ran with both reply values. Each produced one submission and one release. The restart control drops the pending future and creates another with the same ticket. The peer receives two submissions and one release. The assertions also check which owner's waker was notified.

## The checked native worker

The first native interface let `release` consume an `AnsweredClose`. A mutation moved release before cleanup's permission. Core admitted the program because it consumed its owner exactly once. The socket peer observed the terminal marker before cleanup released its holder.

The final library obtains permission while it still owns the answered holder. It reads that holder's private ID, supplies it to the provider, and moves the same holder into a `ReleaseReady` on success. A refusal returns the original holder. Only `ReleaseReady` can be consumed by `release`. Clients can name this public resource. Only the defining module can pack or unpack it. The earlier mutation now fails at its call to `release`, alongside five other misuses including resubmission, forgetting a pending ticket, and forging permission. [Library](ticket.vive) · [Worker](drive.vive) · [Rejected mutation](early-release.vive)

The compiler emitted C for the checked worker. The Rust fixture keeps that worker on its own thread. Each pending poll returns after the native frame has recovered its `PendingClose`. A ready poll returns while the native library still holds its `AnsweredClose` and awaits permission. The provider refuses permission once without consuming the holder, then waits for the cleanup owner's signal. Each worker checks its provider history after returning, and the peer independently checks actual datagrams. Both Clang 18 at `-O3` and GCC 13 with native C ASan/UBSan matched the eight Rust handoffs. A ninth scenario used two sockets with the same numeric ticket and opposite replies. Settling one left the other pending. Rust and its thread machinery were uninstrumented. [Native test adapter](native_worker.rs) · [Replay](check_native.py)

In the [recorded x86-64 comparison](https://github.com/vive-code-lang/vive/tree/8e14ec7e68a3005cc13a5f35c8d5ca8e5a232589/core/design/protocol-obligations/pending-close), the earlier Clang worker that fell through on a permission refusal was 148 bytes. The worker that retains the holder and retries is 157 bytes. Keeping exactly that retry path and removing only the private `ReleaseReady` type also produced 157 bytes, with identical `.text` and call relocations. The unprotected control accepts the premature release. This compares the generated worker, excluding the Rust host and foreign functions. [Hand-sequenced source control](manual-permission.patch)

## Permission at the compiled call

The [instruction-level proof at `8e14ec7e68`](https://github.com/vive-code-lang/vive/tree/8e14ec7e68a3005cc13a5f35c8d5ca8e5a232589/core/design/protocol-obligations/pending-close) runs the library and client through that revision's checker. It recognizes the former `readRef` instruction. Use the pinned study for this proof and its replay commands. The model and socket checks above exercise the current checkout. The pinned proof covers the nine instructions of `authorize`, the retained word provider and the caller's retry and release sites. The proof runs ordinary instructions through the existing reference machine. At the one foreign call it uses Core's word-ABI projection and records the input offered to the provider. Separate theorems check the real machine's caller entry and return-slot restoration. [Checked permission-step correspondence](https://github.com/vive-code-lang/vive/blob/8e14ec7e68a3005cc13a5f35c8d5ca8e5a232589/core/design/protocol-obligations/pending-close/PermissionStep.lean)

The single-call result accepts arbitrary word IDs, stored word answers and staged provider words. A refusal preserves the entire holder and leaves the ready slot vacant. Success moves that holder into the ready slot. When the caller resumes, refusal selects the same call site and success selects release.

The task-protocol comparison uses the word encoding of a Boolean answer. For every observed finite sequence of these calls, each next visit receives the previous visit's returned slots and reference memory. Every visit offers the original ID. Projecting the recorded refusals to task waits and a grant to permission gives the same final holder state. There are such executions for any finite number of refusals, with or without a final grant. The provider still determines whether an external grant occurred and which endpoint it represents.

## What the adapter promises

The model relies on the adapter recording an observable send before cancellation can take custody. It also assumes the provider implements the declared outcomes and grants permission for the specific holder. A refused native permission call has no external effect and leaves the holder waiting. A provider that can lose the ticket during submission or perform externally visible work during another unresolved poll must expose that state in its protocol.

The scheduler theorem covers one ticket. The compiled-call proof covers authorization, including repeated refusal and caller-slot restoration. The native experiment checks selected schedules, including two independent endpoints. It uses a worker thread per active operation, synchronous test barriers inside Rust polling, explicit waking and a terminal datagram as a release marker. A full refinement of the C and Rust adapter, production executor behavior, descriptor lifetime, process crashes, eventual replies and a real asynchronous Regolith binding require separate evidence.
