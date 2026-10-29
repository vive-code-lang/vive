# Progress for finite channel networks

A frontend can describe a worker by its ordered sends and receives. Each action names a channel and a message type. The whole signature also identifies the unique sender and receiver for each channel. `Effects.infer` checks this information without needing the payloads. `Effects.certifies` checks a supplied schedule. Both run at admission time. [Effect API and proof](../../../Vive/Deadlock/Effects.lean)

Consider a requester that sends two words and then receives two replies. Each queue has one slot. The server can receive a word, reply, receive the next word and reply again. If it sends both replies before receiving either word, each worker fills its outgoing queue and waits for another slot. Both programs have the same local endpoint types. The native Wire library can admit both as ordinary clients. The finite-network checker accepts the first ordering and refuses the second. [Network model](../../../Vive/Deadlock.lean) · [Cases with arbitrary payloads](Cases.lean)

Lean proves that every candidate schedule certifies the concrete network exactly when it certifies its communication signature. A successful check therefore supplies progress from every reachable unfinished state of the model, for every payload with those effects. Eventual completion requires a scheduler that serves continuously enabled workers. The model has finite straight-line scripts, capacity-one single-producer/single-consumer queues, open endpoints and successful I/O. A frontend applying this guarantee must establish that its source follows the signature, including any branches that change communication order. The existing bounded progress checker for Core's System interpreter checks a different source profile. [Progress and fairness theorems](../../../Vive/Deadlock.lean) · [Checked System clients](../../../design/protocol-obligations/fifo-progress/README.md)

Run the two parametric examples and print the concrete model scripts from `core/` with the pinned Lean toolchain.

```sh
lake build Vive.Deadlock.Effects
lake env lean --run bench/concurrency/network-effects/Cases.lean
```

## Native replay

The replay lowers the command lists printed by Lean into two ordinary session clients. The root prepares four tagged, one-word messages before opening either capacity-one queue or launching a worker. The host supplies the two request words and the two reply bits at runtime. The bit lane uses the low bit of its input word. The checker rejects both a send with the wrong endpoint tag and a dispatch that exchanges a prepared number message with a reply. [Worker and root source](client.vive.in) · [Source generation and invocation](replay.py)

The observer records all four physical payload backings before the first queue opens. Each successful send and receive passes the original pointer. The completing client frees every backing once and closes all four endpoints. For the cyclic case it observes both second sends entering condition waits, acquires both released provider mutexes, checks that the first messages still occupy the two queues and confirms nobody has called receive. This observer exits its own intentionally stuck process. Only a completing execution closes the four endpoints and runs normal process cleanup. The watchdog treats a missing observation as a test failure. [Native observer](observer.c) · [Stock provider](../../../runtime/owned_channel.c)

The earlier fixture allocated each message inside its sending worker. Under persistent allocation refusal, the good-order process opened both queues and attempted its first allocation eight times without sending. The current root returns on the first denied allocation and releases any prepared messages in reverse order. Refusing the second queue closes the first pair. Refusing dispatch closes both pairs and retires all four messages. All refusal paths preserve the caller’s output sentinels. [Setup fault injection](setup.c)

Run from `core/` on Linux. Each command checks 25 input tuples in both orderings and seven setup failures per ordering. The optimized GCC and Clang builds and the fatal GCC sanitizer build produced the same 50 communication observations and 14 refusal results per profile.

```sh
lake build nativeC vive Vive.Deadlock.Effects
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-gcc --cc gcc
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-clang --cc clang-18
python3 bench/concurrency/network-effects/replay.py /tmp/vive-network-san --cc gcc --sanitize
```
