# Progress for finite channel networks

A frontend can describe a worker by its ordered sends and receives. Each action names a channel and a message type. The whole signature also identifies the unique sender and receiver for each channel. `Effects.infer` checks this information without needing the payloads. `Effects.certifies` checks a supplied schedule. Both run at admission time. [Effect API and proof](../../../Vive/Deadlock/Effects.lean)

Consider a requester that sends two words and then receives two replies. Each queue has one slot. The server can receive a word, reply, receive the next word and reply again. If it sends both replies before receiving either word, each worker fills its outgoing queue and waits for another slot. Both programs have the same local endpoint types. The native Wire library can admit both as ordinary clients. The finite-network checker accepts the first ordering and refuses the second. [Network model](../../../Vive/Deadlock.lean) · [Cases with arbitrary payloads](Cases.lean)

Lean proves that every candidate schedule certifies the concrete network exactly when it certifies its communication signature. A successful check therefore supplies progress from every reachable unfinished state of the model, for every payload with those effects. Eventual completion requires a scheduler that serves continuously enabled workers. The model has finite straight-line scripts, capacity-one single-producer/single-consumer queues, open endpoints and successful I/O. A frontend applying this guarantee must establish that its source follows the signature, including any branches that change communication order. The existing bounded progress checker for Core's System interpreter checks a different source profile. [Progress and fairness theorems](../../../Vive/Deadlock.lean) · [Checked System clients](../../../design/protocol-obligations/fifo-progress/README.md)

Run the two parametric examples and print the concrete model scripts from `core/` with the pinned Lean toolchain.

```sh
lake build Vive.Deadlock.Effects
lake env lean --run bench/concurrency/network-effects/Cases.lean
```

## Certification from source

Framed procedures can opt in with `fn run [deadlock_free](...)` or `proc net deadlock_free in ...`. The replay also submits both generated clients under this promise. The checker infers channel identities through the session library, the workers and their join. It accepts the peer that alternates receives and replies and rejects the two blocked sends. Ordinary clients still compile in both orders.

[Resource analysis](../../../Vive/Core/Effects/Flow.lean) projects the reachable control flow, including both exits and an unstarted join. [Progress, lock ordering and channel blocking](../../../Vive/Core/Effects/Progress.lean) prove properties of that projected machine. Source projection, linked facts and native providers remain trusted. This check provides no termination or scheduling guarantee.

## Native replay

The replay lowers the command lists printed by Lean into two ordinary session clients. The root prepares four tagged, one-word messages before opening either capacity-one queue or launching a worker. The host supplies the two request words and the two reply bits at runtime. The bit lane uses the low bit of its input word. The checker rejects both a send with the wrong endpoint tag and a dispatch that exchanges a prepared number message with a reply. [Worker and root source](client.vive.in) · [Source generation and invocation](replay.py)

The observer records all four physical payload backings before the first queue opens. Each successful send and receive passes the original pointer. The completing client frees every backing once and closes all four endpoints. For the cyclic case it observes both second sends entering condition waits, acquires both released provider mutexes, checks that the first messages still occupy the two queues and confirms nobody has called receive. This observer exits its own intentionally stuck process. Only a completing execution closes the four endpoints and runs normal process cleanup. The watchdog treats a missing observation as a test failure. [Native observer](observer.c) · [Stock provider](../../../runtime/owned_channel.c)

The earlier fixture allocated each message inside its sending worker. Under persistent allocation refusal, the good-order process opened both queues and attempted its first allocation eight times without sending. The current root returns on the first denied allocation and releases any prepared messages in reverse order. Refusing the second queue closes the first pair. Refusing dispatch closes both pairs and retires all four messages. All refusal paths preserve the caller’s output sentinels. [Setup fault injection](setup.c)

To check admission and [instruction-level progress](../../../Vive/Core/Effects/Execution.lean)
on either platform, run these commands from `core/`.

```sh
lake build vive viveCoverage Vive.Deadlock.Effects
python3 bench/concurrency/network-effects/replay.py --proof-only
```

For the native observer, run from `core/` on Linux. Each command checks 25 input tuples in both orderings and seven setup failures per ordering. The optimized GCC and Clang builds and the fatal GCC sanitizer build produced the same 50 communication observations and 14 refusal results per profile.

```sh
lake build nativeC vive viveCoverage Vive.Deadlock.Effects
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-gcc --cc gcc
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-clang --cc clang-18
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-san --cc gcc --sanitize
```

## Inferring a worker's ordered interactions

A frontend can call `Vive.Core.FiniteWorker.infer` on a specialized, checked Core procedure. The library assigns labels to its trusted foreign leaves. The checker follows ordinary calls, returns, jumps and both successors of each data-dependent instruction. It returns a word only if all explored branches return successfully with the same interactions within the instruction budget. An inconclusive result leaves the procedure eligible for ordinary compilation. The checker runs during analysis and introduces no runtime operation. [Inference](../../../Vive/Core/FiniteWorker.lean)

Lean proves that each successful ordinary step of the Core reference machine extends the checked path, with arbitrary slots, memory, allocation policy and suspended callers. A committed provider call advances to its declared success continuation. Every such history is shorter than the accepted budget, and an actual machine stop has exactly the inferred word and successful return. The provider relation supplies its own result slots and memory. Liveness of a blocked provider, general machine totality and native scheduling need separate arguments. [Machine history and return proofs](../../../Vive/Core/Reference/FiniteWorker.lean)

The two-queue example reads the checked dispatch and the two preceding standard opens. It binds each worker's first two occupied formals to its actual sender and receiver. It then inspects every other occupied formal for routes to another endpoint. This profile accepts word-payload protocols, ordinary record fields, and owning stores of inspectable data. For the standard sealed `SessionMessage` it inspects the declared payload fields. Other sealed resources, host values, views and an exhausted budget leave the result inconclusive. A vacant formal carries no incoming value. The checker inspects at most 128 type nodes per extra formal. [Wire projection](WireTrace.lean) · [Capture rule and proof](../../../Vive/Core/FiniteWorker/Captures.lean)

| Ordinary checked source | Inferred result | Native observation on Linux |
| --- | --- | --- |
| Alternating server | A completing eight-operation schedule | Both workers returned and all four payloads were freed. |
| Server sends twice before receiving | Both local words are finite. The network has no completing order. | Both second sends waited on full queues. |
| Two channels with the same message type | Connecting the endpoints across workers admits the same schedule. Connecting each worker to its own receiver has no completing order. | Across GCC and Clang, all six cross-connected cases returned. All six self-connected cases waited on one full and one empty queue. |
| A receive helper spins on zero | Both workers are inconclusive. | Zero on either side reached an unconditional jump back to the same native instruction. Nonzero inputs returned under both GCC builds. |
| Server changes its read order on zero | The requester has one word. The server is inconclusive. | The server executed `RRSS` on zero and `RSRS` on nonzero. All six GCC and Clang runs returned. |

An earlier version certified a third queue as if it were one of the two preceding opens. The server received on an additional receiver, then put its unused original receiver back in that formal. Both workers had the expected local words. The requester actually waited to send on a full queue while the server waited on an empty one. Putting the third receiver inside a record had the same effect. The corrected analysis checks the fields of the instantiated record. A record with only a `word` field still passes even when its phantom type parameter names a receiver. An empty store whose elements could hold receivers is conservatively outside the profile and can still execute normally. [Checked source cases](captures.py) · [Observation of the two native waits](capture_wait.c)

From `core/`, exercise the inference and the actual Linux workers.

```sh
lake build nativeC vive Vive.Deadlock.Effects Vive.Core.FiniteWorker.Captures
python3 bench/concurrency/network-effects/captures.py /tmp/vive-network-captures --cc gcc --cc clang
```

For the two complete local words the smallest accepted budget was 64 instructions. The bound counts actual ordinary steps and committed provider events. It excludes time spent waiting. The probe below also emits the native C for the two wiring variants and the two data-dependent workers.

```sh
lake build nativeC vive Vive.Core.Reference.FiniteWorker Vive.Deadlock.Effects Vive.Core.FiniteWorker.Captures
python3 bench/concurrency/network-effects/workers.py /tmp/vive-worker-words
```
