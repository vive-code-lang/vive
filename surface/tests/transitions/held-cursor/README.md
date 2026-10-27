# Closing is not releasing ownership

This fixture freezes the next resource boundary before extending Surface.
Core's published [cursor library](../../../../core/design/protocol-obligations/regolith/README.md)
has three distinct opaque types. `close_cursor` consumes `LiveCursor` and
produces `HeldCursor` on **both** ordinary outcomes. The holder still owns its
transaction. `release_cursor` consumes the holder and returns that transaction
on both outcomes under this adapter's convention. `commit_txn` retains the
transaction on refusal. Only `abort_txn` consumes its input on both outcomes
without transferring another obligation.

The declaration facts are independent expectations for the public Core query,
not a second custody checker or a native identity theorem. Query occupancy
alone cannot prove that a returned transaction is the original instance; retain
Core's checked private library, conditional trace proof and native observer as
separate evidence. Another transaction may commit while this holder remains
live. Neither a generic resource flag nor the name `close` supplies disposal
authority.

The current Surface boundary must reject five misleading prototype mappings in
`rejections.json`. Do not relax them by silently discarding returned resources
or treating a retained refusal as consumption. Future resource-valued outcomes
must carry every owner/cause on each arm and keep continuation and trap duties
explicit. The existing private *copyable* outcome parameter feature supplies no
permission to copy these values.

`transaction.vive` deliberately exercises only the already implemented
begin/abort path against the same actual library. Its nine independent cases
cover acquisition refusal, abort refusal that consumes, zero transaction IDs,
input guards and modeled body traps. Native observations must record the
original transaction ID at abort and exactly one call, with no open/close/
release/commit operation. Ordinary abort error zero remains an error; a modeled
trap still publishes no output. The checked reference model and native provider
are separate witnesses. These cases do not claim generated cursor transitions,
remote rollback success, actual database execution or cancellation safety.

Source and oracle are frozen before this replay. Later mutations must be
identified separately. Keep the original owner-policy and broader RP/SSH cases;
this concrete example does not replace the general resource plan.

## Replay and limits

```sh
python3 surface/tests/transitions/held-cursor/replay.py --lake /path/to/lake \
  --cc clang --artifacts /tmp/vive-held-boundary --report /tmp/vive-held-boundary.json
```

Both Clang and GCC pass 18 reference and 54 native observations, the six queried
contracts, five refused Surface mappings and two native authority refusals.
Three corrupted query records are detected. Two deliberately modified, admitted
Core libraries skip the provider abort or change the transaction identity; the
independent observer rejects both. These mutations occur only in temporary
copies. The original Core library and Surface source remain unchanged.

Core's existing `HeldCursor.lean` theorem was also checked separately. Its
conditional trace model requires release of the particular holder before the
original transaction commits; its reported axioms are `propext`,
`Classical.choice` and `Quot.sound`. This is distinct from the separate
`proofs/lean/` Turing-model audit and does not prove this Surface/native bridge.
