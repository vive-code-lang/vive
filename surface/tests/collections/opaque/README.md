# Reusable opaque resource modules

The development candidate lets a Surface module publish a resource and checked
operations without exposing its representation or widening the native ABI.
It is being qualified; paired D46/C45 and native receiver evidence are pending.
Read the [qualification contract](PROTOCOL.md) before extending it.

The library declares the type and one explicit checked finalizer:

```vive
pub resource Numbers using release;
pub acquire(cap:Count) -> Result[Numbers,Refused] = vector_init[word];
pub release(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];
```

Importers call the public operations. Only the declaring module can bind Core
operations against that resource, so repeating a prototype cannot recover a
private constructor or terminal. Equal physical layouts do not merge nominal
identities. Two aliases of the same module still refer to the same type.
Ordinary public Surface helpers may retain one explicitly declared `edit` owner.
Resource-bearing operations appear in the source API as `surface_only`; choosing
one as a native entry rejects. Public scalar signatures retain their old API.

Peer freeze `5edd5665` precedes candidate `d5527443`. Core found a successful
provider-binding forgery in that candidate; `2f366d72` restricts bindings to the
defining module. These original Mogball commits are preserved in the merge.
The `forgery/` fixture is a separately authored reproduction of Core's reported
private-constructor bypass. Its runner extracts the exact historical Surface
compiler, uses a real checked Core query and compares both call modes with the
corrected compiler. The literal outputs 42, 7 and 63 identify successful old
admission, not accepted language behavior. Current refusal must leave existing
output and map files untouched. Its local execution is still pending.

An independent older inference defect is repaired separately at `a4bfc72c`:
private inference cannot invent owner parameters after the signature checks.

The [independent larger-of-two packet](peer/README.md) preserves the peer's
unaltered caller, literal 192-case tape, original observation streams and portable
receiver. The author supplied the rule and source; the technical director later
expanded its input grid. That evidence is attributed, not a local execution.
The original 32 vector allocation cases remain a separate, unchanged oracle.
The `guarded/` caller additionally reaches a public edit helper in another module
and a private finalizer on a modeled trap. Local qualification will compare all
these programs through real Core admission, Reference and native output.

The reported three-client saving is 1,068 to 864 authored tokens, counting the
shared library once; one client instead grows from 436 to 460. These are peer
counts pending local recount, not a comparison with the strongest Core controls
or a whole-agent cost result. Neither minimum 2x gate is met. Anchored operation
states, split owner results, asynchronous finalization and host-owned resource
transport remain separate work.
