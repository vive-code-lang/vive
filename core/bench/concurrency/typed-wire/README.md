# Two layouts on one session

The client declares a word header followed by a cursor packet. `WireStep<Tag,Element,Tail>` and its high-level alias `SessionNext<Tag,Element,Tail>` name the exact next payload and remaining phases. The message wrapper carries a `buffer<Element>`. A send consumes the old endpoint only on success. Refusal returns the same endpoint and live payload, permitting a retry or an explicit abort. Both endpoint types hide the queue identity inside the module that owns the trusted descriptor declarations.

The native observer checks the same queue ID for both phases, the 8-byte and 16-byte allocations, and the exact backing address used on a full-queue retry and the subsequent receive. One path closes the receiver after the header and recovers the original Rust cursor on the sender. Another denies allocation of the second payload after the header has been delivered. Ordinary optimized Clang and fatal ASan/UBSan each ran nine roots with six queue refusals, six cursor closes, three closes on the receiving worker, six word reads, six EOFs and zero live cursors. The Rust library is the original optimized fixture; the sanitizer instruments the generated C, provider and observer.

The six source mutations cover the wrong send or receive layout, an advanced sender, premature finish, a thread-affine payload and a forged endpoint. Each exported root also requires the declaring module grants for both the channel and the cursor. The session wrappers need no new foreign authority.

The Lean state relates the sender and receiver phase lists to the single resident slot. It erases the ghost packet tag before taking the same capacity-one provider step. Successful receiving exposes exactly the receiver's current phase and admitted histories preserve that alignment. The model assumes the source method's payload premise at send and serialization of the capacity-one provider. The emitted C uses the existing untagged descriptor. [Queue and protocol proofs](../owned-channel/Queue.lean) · [Source program](client.vive)

A prepared finite session keeps both endpoints open and gives the producer one packet for each remaining send. Whenever a receive phase remains, exactly one of send or receive is enabled. The successful transfers preserve FIFO order and empty both phase lists in exactly the combined number of remaining send and receive phases. The two finish operations can then close the empty pair. A scheduler must run the enabled endpoint. This statement covers one prepared pair. A separate network model gives a concrete two-channel cycle in which both sides have well-typed protocols and neither can make progress. [Finite-session proof](../owned-channel/Progress.lean) · [Network counterexample](../../../Vive/Deadlock.lean)

The separate word-only client was compiled with this edition’s implementation at `b7285840`. Its typed and phase-erased Clang 18 `-O3` objects and stripped executables are byte-identical. Object text occupies 829 bytes and linked text occupies 1,792 bytes. At `-Oz`, typed object and executable text are each 26 bytes larger than their erased controls. The stripped file size is 14,632 bytes in all four builds. The comparison exercises the same word workload, provider, linker and resource checks. It measures code size, not throughput or the mixed-layout program’s size. [All size rows](word-footprint.tsv) · [Reproducer](../owned-channel/footprint.py)

From `core/`:

```sh
python3 bench/concurrency/typed-wire/check.py /tmp/vive-typed-wire --clang clang-18
lake env lean bench/concurrency/owned-channel/Queue.lean
```

To check the finite-session proof directly, run the following from `core/` with its pinned Lean toolchain. The temporary directory holds the compiled queue model.

```sh
proof_dir=$(mktemp -d)
(cd bench/concurrency/owned-channel && lean -o "$proof_dir/Queue.olean" Queue.lean && LEAN_PATH="$proof_dir" lean Progress.lean)
```

## Sending a receiver to another worker

`Courier` carries a `WireReceiver<Words>`. The sending worker moves that receiver through the courier, then sends the input word on the data channel. The other worker starts with only the courier receiver. It must receive the data receiver before it can read the word. The ordinary type checker rejects using the original receiver after it moves into the outgoing batch. Substituting a sending endpoint for the declared payload also fails to type-check. [Vive source](delegate_receiver.vive)

The native observer checked that both send/receive pairs used the same backing pointers and that the handle delivered through the courier was the one created for the data queue. It tracks payload allocations and successful closes of each endpoint. The seven injected refusals cover both payload allocations, each queue open, worker startup, sending the grant, and sending the data after the grant has transferred. Each failure preserves the caller's output and is followed by a successful retry in the same process. The finite-network example gives this program an inconclusive result because it models two fixed channels carrying words. [Native observations](delegation_observer.c) · [Reproducer](delegation.py)

On x86-64 Linux with the compiler at `1881f4d7`, each of GCC 13.3, Clang 18.1 and GCC with fatal ASan/UBSan ran 24 histories and 45 calls, including 21 immediate retries. The size control uses the same tasks, queues, buffer moves and refusal paths. Its channel type specifies the element and leaves out the protocol phases. Both variants returned the same physical observations on all 45 calls per optimized compiler. Clang produced byte-identical stripped executables at `-O2` and `-Os`, each 14,480 bytes. Compared with the control, GCC's protocol object had 18 fewer `.text` bytes at `-O2` and 138 more at `-Os`. The stripped file sizes matched within each GCC pair. [Section sizes](delegation-size.tsv) · [Size reproducer](delegation_size.py)

Run the following from `core/` on Linux.

```sh
lake build vive nativeC
python3 bench/concurrency/typed-wire/delegation.py /tmp/vive-delegation-gcc --cc gcc
python3 bench/concurrency/typed-wire/delegation.py /tmp/vive-delegation-clang --cc clang-18
python3 bench/concurrency/typed-wire/delegation.py /tmp/vive-delegation-san --cc gcc --sanitize
python3 bench/concurrency/typed-wire/delegation_size.py /tmp/vive-delegation-size
```

### Progress after a receiver changes hands

The producer and consumer each perform four queue operations. The Lean model runs those operations against two instances of the existing capacity-one provider. For any original receiver and word, every reachable, unfinished state has an enabled worker. Every choice of enabled worker reaches the same terminal state after eight committed operations. The courier delivers the original receiver before the consumer's data read. The proof derives that ordering from the two worker programs. The data queue performs its ordinary operations without an added authority check. At completion the word has arrived, the queues are empty and all four ends are closed. Each prefix preserves both values across the sender's outgoing batch, the resident slot and the provider's record of delivery. [Progress and custody proofs](Delegation.lean) · [Queue semantics](../owned-channel/Queue.lean)

The model has 22 complete event orders. A test observed successful transitions inside the actual provider mutexes. With GCC 13.3 and Clang 18.1, each compiler ran all 22 directed schedules and 64 calls with ordinary scheduling. Each undirected call in this run completed the producer's four operations first. Lean replay accepted all 172 native histories across the two compilers. Moving the data read ahead of the courier receive invalidated the proof, as did closing the courier sender before sending. The proof covers committed queue operations on the successful path of this source example. Execution still depends on the scheduler running enabled workers. The source program, its explicit refusal paths and the C provider are exercised separately. [History replay](DelegationTrace.lean) · [Native observer](delegation_schedule.c)

Run from `core/` with the pinned Lean toolchain and the built `vive` and `nativeC` tools.

```sh
python3 bench/concurrency/typed-wire/delegation_orders.py /tmp/vive-delegation-orders-gcc --cc gcc
python3 bench/concurrency/typed-wire/delegation_orders.py /tmp/vive-delegation-orders-clang --cc clang-18
```

### Batches in the compiled worker

The source worker checker can infer both sends and both sender closes. It leaves the receiver inconclusive because it explores repeated successful takes from the same batch. The reference machine has a stronger fact. Taking from a nonempty owning buffer transfers the last item and shortens its live prefix by one. A take from an empty buffer selects the refusal edge and preserves storage. These facts hold for arbitrary payloads, capacity, memory and allocation policy. In the singleton case, the machine transfers the original item to the distinct vacant slot and leaves the buffer empty. [Primitive semantics](../../../Vive/Values/Reference/Primitive.lean) · [Machine steps](../../../Vive/Values/Reference/Machine.lean)

The replay starts the real specialized receiver at each of its two take sites, after the external queue has delivered its batch. It checks 19 word drains, including empty batches with spare capacity and a 257-word batch, and nine single-receiver batches. The word loop finishes with the XOR of its inputs. The grant loop exposes the original record, then exits and releases the empty batch when it resumes after the data handle is consumed. These runs cover the local machine instructions between external calls. The provider observations above cover the queue transitions. [Replay](DelegationDrain.lean)

```sh
lake env lean --run bench/concurrency/typed-wire/DelegationDrain.lean bench/concurrency/typed-wire/delegate_receiver.vive
```

The word-drain recognizer inspects the specialized worker’s checked instructions. It recognizes a take from an owning buffer, a binary operation on the accumulator and popped word, a drop of the word, and a jump back to the take. The empty edge must leave those four instructions. For any finite batch of `n` words and any incoming accumulator, the Lean theorem follows exactly `4n + 1` original interpreter steps to that edge. It gives the final reduction in pop order, an empty buffer of the original capacity, and an unchanged call stack, memory, provider-event history and every unrelated slot. Other live endpoints in the frame keep their identities. The checker adds no code to the executable. [Recognizer and machine proof](../../../Vive/Values/Reference/WordDrain.lean)

The inner word loop qualifies with no fixed bound on its incoming length. The outer loop calls the data channel once per received endpoint and does not qualify. The general worker inference still withholds a result for this receiver. Its existing guarantee bounds the total number of machine steps by a fixed budget. The new `beyond_budget` theorem shows exactly why an admitted local fold with enough real input cannot satisfy that old guarantee. In the interpreter replay the 257-word batch took 1,029 steps, and the live endpoint in the unrelated slot survived every case.

The complete handoff also has an end-to-end comparison against handwritten C using the same queue provider, Rust synchronous channels and C++ promises. The single-CPU case exposes a provider cost that standalone code sizes and two-core medians miss. [Full-call timings, controls and samples](cost/README.md)
