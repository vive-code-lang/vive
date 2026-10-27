# Cancellation after an observable submission

A close operation can send a request and return `Pending` in the same poll. If cancellation drops the future and starts close again, a peer can receive the request twice. This example keeps the submitted operation and transfers its remaining work to a cleanup owner. [Rust Future](https://doc.rust-lang.org/std/future/trait.Future.html)

## The library protocol

| Phase | Operation | Next phase |
| --- | --- | --- |
| Live | Submit this ticket | Pending |
| Pending | Observe the answer | Answered, with success or error |
| Answered | Release the holder | Released, retaining the answer |
| Released | Publish completion | One receipt with that answer |

The existing Core task machine treats an absent response as a step that preserves the current program and external state. To describe the first effectful Rust poll, the adapter records submission and advances to Pending before waiting for an answer. Cancellation transfers the program at its current phase. Recovery from Pending can observe the original ticket. Recovery from Answered still owes the separate release. The library checker rejects a fresh submission from Pending.

`schedules` instantiates the existing `TaskProtocol.all_schedules` theorem with one transferable obligation. For every finite event list starting in its handoff world, the external history contains at most one submission and at most one release of that ticket. A finished task has exactly one receipt, one submission and one release with the observed result. A task still owned by cleanup has no receipt. The provider appends every submission and release, so duplicate calls would be observable. The proof also evaluates cancellation with a pending answer and cancellation after either answer but before release. [Lean proof](PendingClose.lean)

## The socket witness

A Rust worker and a cleanup owner transfer either the same pinned future or its completed holder through a typed channel. One Unix datagram carries the submission. Consuming the holder sends a different datagram that represents terminal release. The peer supplies the answer and observes both effect counts. [Rust witness](socket_future.rs)

| Handoff | State handed to cleanup |
| --- | --- |
| Before the first poll | The future has performed no I/O. |
| After the first pending poll | The peer has received the ticket. |
| After the reply arrives | The old worker was woken. Cleanup immediately polls the transferred future and reads the answer. |
| After the worker reads the reply | Cleanup receives the answered holder and releases it. |

All four placements ran with both reply values. Each produced one submission and one release. The restart control drops the pending future and creates another with the same ticket. The peer receives two submissions and one release. The assertions also check which owner's waker was notified.

Run from `core/` after building the pinned Lean project. The Rust witness uses the standard library on Unix.

```sh
lake env lean design/protocol-obligations/pending-close/PendingClose.lean
rustc --edition=2024 -O design/protocol-obligations/pending-close/socket_future.rs -o /tmp/vive-pending-close
/tmp/vive-pending-close
```

## What the adapter promises

The model relies on the adapter recording an observable send before cancellation can take custody. It also assumes the provider implements the declared outcomes. A provider that can lose the ticket during submission or perform externally visible work during another unresolved poll must expose that state in its protocol. This witness models one ticket across a handoff. It exercises a Unix socket and uses a terminal marker for release. Production executor behavior, descriptor lifetime, process crashes, eventual replies and a real asynchronous Regolith binding require separate evidence.
