# A cursor request and reply

Two peers follow one finite dialogue. Starting from `dialog_end`, `dialog_left` prepends a send on the left and a receive on the right. `dialog_right` does the reverse. Each constructor also prepends the tagged element type to the corresponding one-way stream. Only the library can construct the plan or open a peer’s representation. Both peers use the same `dialog_send` and `dialog_receive` procedures. A refused send retains the original peer, message and backing. [Dialogue library](../../../std/duplex_session.vive) · [One-way sessions](../../../std/buffer_session.vive)

Opening allocates two capacity-one queues. Each direction has its own receiver, so a caller polling for a reply cannot consume its outstanding request. If the second allocation fails, the constructor closes both unpublished ends of the first queue and returns the original plan. `dialog_stop` closes the sender first. Once that succeeds, the caller holds a mandatory drain ticket for the incoming queue. Closing a ticket with a resident message refuses and returns the same ticket. `dialog_drain` transfers the resident to the caller, which must settle it. The empty terminal phase admits `dialog_finish` followed by `dialog_close`.

The client sends one real Rust `Box<Cursor>` to a second worker and receives it back using the original buffer backing. The serial control polls for its reply before the service runs. Other cases close the reply receiver before the service sends, stop the client with a resident reply, refuse cursor close once, deny either queue allocation, or refuse the worker launch. The observer checks the two queue identities, pointer transfers, sender and receiver duties, untouched failed outputs, and final Rust live count. The Rust fixture is optimized in both builds. Fatal address/undefined sanitizers instrument the C pieces. [Client](client.vive) · [Observer](host.c) · [Rust fixture](../mobile-buffer/rust-cursor/cursor.rs)

At `f7424129`, both optimized Clang 18 and fatal ASan/UBSan passed 15 roots each. Each closed 12 Rust cursors with eight refused-close retries, six early empty polls, three close refusals with resident replies, three refused reply sends and zero final live cursors. Both produced the same generated C as the earlier D55 issuer for the two exports. Nine source misuse cases and six incomplete module grants rejected. All comparisons are functional. [Source and observations](results.json)

The library uses the existing channel and cursor provider grants. The plan relates protocol phases and payloads. Distinct running pairs can still be used by unrelated workers, and a worker can stop servicing its peer. The one-direction prepared-pair proof and the general network counterexample have separate hypotheses. The fixture exercises a synchronous movable cursor. A transaction-owning asynchronous database stream has a separate close contract.

The published result-field compiler `1a2330f0` generated different C for both duplex entries. In each export, two wrappers now pass the destination field directly to their receive helpers. The same complete native runs and admission cases passed under that compiler. [Compiler cohort](results.json)

The finite dialogue model uses the same capacity-one queue step in both directions. `fromLeft` projects to a left send and a right receive, and `fromRight` projects to the opposite turns. The values on the plan describe the packets the producers have prepared. Peers never inspect those values to choose the direction. An arbitrary poll either advances that peer’s local turn, or leaves both peers and both queues unchanged.

For one matched pair with both queues open, every unfinished reachable state has exactly one peer whose transfer can succeed. Each success consumes one local turn. From an empty pair with `n` messages, completion takes `2n` successful transfers and publishes each direction’s original FIFO sequence to the other peer. A scheduler that keeps polling only the waiting peer can still stall. The proof covers serialized send and receive operations on two open queues. The native fixture separately exercises close refusal, setup failure and ownership of a Rust cursor. [Dialogue model](Dialogue.lean) · [One-way provider](../owned-channel/Queue.lean) · [Cyclic network example](../../../Vive/Deadlock.lean)

A peer can stop before the end of its plan. Once the remote sender has stopped and the incoming ticket is still live, closing an empty lane succeeds immediately. Closing a lane with a resident packet refuses and leaves the ticket intact. One receive returns that packet at the ticket’s current phase. Closing the now-empty ticket succeeds. The model preserves the sender’s unsent packets and the receiver’s earlier deliveries. The caller owns the delivered value and must settle its own resource duties. [Shutdown proof](Shutdown.lean)

The sequential native client exercises this path with a real Rust cursor. On all three inputs, the observer recorded the reply sender stopping, the first receiver close refusing, the original backing arriving, and the receiver closing. The optimized and sanitized executables observed the same order. [Ordered observations](results.json)

Run from `core/` with built `vive` and `nativeC`, Clang 18 and Rust 1.95.

```sh
python3 bench/concurrency/duplex-session/check.py /tmp/vive-duplex --clang clang-18
```

To check both models, build their two standalone imports in order with the Core Lean toolchain. From `core/bench/concurrency/duplex-session/` run the following commands.

```sh
proof_dir=$(mktemp -d)
cd ../owned-channel
lean -o "$proof_dir/Queue.olean" Queue.lean
LEAN_PATH="$proof_dir" lean -o "$proof_dir/Progress.olean" Progress.lean
cd ../duplex-session
LEAN_PATH="$proof_dir" lean Dialogue.lean
LEAN_PATH="$proof_dir" lean Shutdown.lean
```
