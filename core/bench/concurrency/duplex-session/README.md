# A cursor request and reply

Two peers follow one finite dialogue. Starting from `dialog_end`, `dialog_left` prepends a send on the left and a receive on the right. `dialog_right` does the reverse. Each constructor also prepends the tagged element type to the corresponding one-way stream. Only the library can construct the plan or open a peer’s representation. Both peers use the same `dialog_send` and `dialog_receive` procedures. A refused send retains the original peer, message and backing. [Dialogue library](../../../std/duplex_session.vive) · [One-way sessions](../../../std/buffer_session.vive)

Opening allocates two capacity-one queues. Each direction has its own receiver, so a caller polling for a reply cannot consume its outstanding request. If the second allocation fails, the constructor closes both unpublished ends of the first queue and returns the original plan. `dialog_stop` closes the sender first. Once that succeeds, the caller holds a mandatory drain ticket for the incoming queue. Closing a ticket with a resident message refuses and returns the same ticket. `dialog_drain` transfers the resident to the caller, which must settle it. The empty terminal phase admits `dialog_finish` followed by `dialog_close`.

The client sends one real Rust `Box<Cursor>` to a second worker and receives it back using the original buffer backing. The serial control polls for its reply before the service runs. Other cases close the reply receiver before the service sends, stop the client with a resident reply, refuse cursor close once, deny either queue allocation, or refuse the worker launch. The observer checks the two queue identities, pointer transfers, sender and receiver duties, untouched failed outputs, and final Rust live count. The Rust fixture is optimized in both builds. Fatal address/undefined sanitizers instrument the C pieces. [Client](client.vive) · [Observer](host.c) · [Rust fixture](../mobile-buffer/rust-cursor/cursor.rs)

At `f7424129`, both optimized Clang 18 and fatal ASan/UBSan passed 15 roots each. Each closed 12 Rust cursors with eight refused-close retries, six early empty polls, three close refusals with resident replies, three refused reply sends and zero final live cursors. Both produced the same generated C as the earlier D55 issuer for the two exports. Nine source misuse cases and six incomplete module grants rejected. All comparisons are functional. [Source and observations](results.json)

The library uses the existing channel and cursor provider grants. The plan relates protocol phases and payloads. Distinct running pairs can still be used by unrelated workers, and a worker can stop servicing its peer. The one-direction prepared-pair proof and the general network counterexample have separate hypotheses. The fixture exercises a synchronous movable cursor. A transaction-owning asynchronous database stream has a separate close contract.

Run from `core/` with built `vive` and `nativeC`, Clang 18 and Rust 1.95.

```sh
python3 bench/concurrency/duplex-session/check.py /tmp/vive-duplex --clang clang-18
```
