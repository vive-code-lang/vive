# Progress for finite channel networks

A frontend can describe a worker by its ordered sends and receives. Each action names a channel and a message type. The whole signature also identifies the unique sender and receiver for each channel. `Effects.infer` checks this information without needing the payloads. `Effects.certifies` checks a supplied schedule. Both run at admission time. [Effect API and proof](../../../Vive/Deadlock/Effects.lean)

Consider a requester that sends two words and then receives two replies. Each queue has one slot. The server can receive a word, reply, receive the next word and reply again. If it sends both replies before receiving either word, each worker fills its outgoing queue and waits for another slot. Both programs have the same local endpoint types. The native Wire library can admit both as ordinary clients. The finite-network checker accepts the first ordering and refuses the second. [Network model](../../../Vive/Deadlock.lean) · [Cases with arbitrary payloads](Cases.lean)

Lean proves that every candidate schedule certifies the concrete network exactly when it certifies its communication signature. A successful check therefore supplies progress from every reachable unfinished state of the model, for every payload with those effects. Eventual completion requires a scheduler that serves continuously enabled workers. The model has finite straight-line scripts, capacity-one single-producer/single-consumer queues, open endpoints and successful I/O. A frontend applying this guarantee must establish that its source follows the signature, including any branches that change communication order. The existing bounded progress checker for Core's System interpreter checks a different source profile. [Progress and fairness theorems](../../../Vive/Deadlock.lean) · [Checked System clients](../../../design/protocol-obligations/fifo-progress/README.md)

Run the two parametric examples and print the concrete model scripts from `core/` with the pinned Lean toolchain.

```sh
lake build Vive.Deadlock.Effects
lake env lean --run bench/concurrency/network-effects/Cases.lean
```
