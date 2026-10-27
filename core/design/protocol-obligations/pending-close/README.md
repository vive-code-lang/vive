# Cancellation after an observable submission

A close operation can send a request and return `Pending` in the same poll. If cancellation drops the future and starts close again, a peer can receive the request twice. This example keeps the submitted operation and transfers its remaining work to a cleanup owner. [Rust Future](https://doc.rust-lang.org/std/future/trait.Future.html)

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

The final library obtains permission while it still owns the answered holder. It reads that holder's private ID, supplies it to the provider, and moves the same holder into a private `ReleaseReady` on success. A refusal returns the original holder. Only `ReleaseReady` can be consumed by `release`. Clients cannot construct that phase themselves. The earlier mutation now fails at its call to `release`, alongside five other misuses including resubmission, forgetting a pending ticket, and forging permission. [Library](ticket.vive) · [Worker](drive.vive) · [Rejected mutation](early-release.vive)

The compiler emitted C for the checked worker. The Rust fixture keeps that worker on its own thread. Each pending poll returns after the native frame has recovered its `PendingClose`. A ready poll returns while the native library still holds its `AnsweredClose` and awaits permission. The provider refuses permission once without consuming the holder, then waits for the cleanup owner's signal. Each worker checks its provider history after returning, and the peer independently checks actual datagrams. Both Clang 18 at `-O3` and GCC 13 with native C ASan/UBSan matched the eight Rust handoffs. A ninth scenario used two sockets with the same numeric ticket and opposite replies. Settling one left the other pending. Rust and its thread machinery were uninstrumented. [Native test adapter](native_worker.rs) · [Replay](check_native.py)

On x86-64, the earlier Clang worker that fell through on a permission refusal was 148 bytes. The worker that retains the holder and retries is 157 bytes. Keeping exactly that retry path and removing only the private `ReleaseReady` type also produced 157 bytes, with identical `.text` and call relocations. The unprotected control accepts the premature release. This compares the generated worker, excluding the Rust host and foreign functions. [Hand-sequenced source control](manual-permission.patch)

Run from `core/` after building the pinned Lean project. The Rust witness uses the standard library on Unix.

```sh
lake env lean design/protocol-obligations/pending-close/PendingClose.lean
rustc --edition=2024 -O design/protocol-obligations/pending-close/socket_future.rs -o /tmp/vive-pending-close
/tmp/vive-pending-close
python3 design/protocol-obligations/pending-close/check_native.py --out /tmp/vive-native-close
```

## What the adapter promises

The model relies on the adapter recording an observable send before cancellation can take custody. It also assumes the provider implements the declared outcomes and grants permission for the specific holder. A refused native permission call has no external effect and leaves the holder waiting. A provider that can lose the ticket during submission or perform externally visible work during another unresolved poll must expose that state in its protocol.

The Lean result covers one ticket in the modeled task machine. The native experiment checks selected schedules, including two independent endpoints. It uses a worker thread per active operation, synchronous test barriers inside Rust polling, explicit waking and a terminal datagram as a release marker. The link between source and model is an explicit phase mapping backed by those observations. A machine-checked refinement of the native adapter, production executor behavior, descriptor lifetime, process crashes, eventual replies and a real asynchronous Regolith binding require separate evidence.
