# Checked collection instances

This protocol was frozen before the connector. The bounded implementation now
has [separate execution evidence](README.md#surface-qualification); the original
expectations and accounting boundaries below remain unchanged.
The existing vector comparison includes 270 authored adapter tokens. Removing
them alone does not pass the gate: its 432-token Surface client still exceeds
the strongest direct Core control at 377/376 tokens. Preserve that comparison
and its independent allocator/refusal cases.

## Inspect before choosing syntax

Query the actual public declarations for `owned_vector.vive` and
`owned_deque.vive`. The first expands `Vector<T>` to `buffer<T>` and exposes no
nominal. The second exposes an opaque `Deque<T>`, as well as an anchored iterator
that must stay outside an ordinary owner binding. Confirm these facts through
the checked query, with exact procedure parameters and both-exit occupancy.

Admit monomorphic Core roundtrips for both at `word`. They must use the existing
library operations, keep the original scalar input and return the inserted
value. Refuse a caller that supplies the wrong collection type and a private
generic function selected from outside its declaring module. These are Core
boundary controls; they do not prove a Surface connector or allocator behavior.

## Intended bounded mapping

The next Surface slice should select an exact public Core procedure instance
at a private prototype and derive each resource's Core type from its explicit
terminal operation. Do not repeat that type in every declaration if the checked
interface already determines it uniquely. Keep public Surface domains explicit
and nominal, separate source resource identities distinct, and the chosen
finalizer visible. Generic application is a boundary operation, not general
Surface polymorphism or permission to instantiate arbitrary layouts.

Before implementation, freeze the spelling and fixtures for:

- Exact closed type arguments, one owner per call, explicit acquire/edit/take
  occupancy and a terminal operation consuming its sole owner on both exits.
- Copied scalar inputs that may be consumed during insertion. Existing opaque
  and transition profiles keep their old gates unless a separately qualified
  rule deliberately extends them.
- Buffer and opaque nominal representations without `pack`/`unpack` adapters.
  No caller-visible construction grant is inferred from a name or resource bit.
- Refusal with a retained collection, success with a consumed item copy,
  guarded pop results, modeled trap cleanup and exactly-once finalization.
- Explicit rejection of unresolved type arguments, mismatched instances,
  key/order constraints, host-owned values, views, anchored/paired types,
  inaccessible procedures and nonterminal release-on-empty policies.

Reuse the complete vector behavior corpus unchanged, including real allocation
denials, values, drop counts, relocation and deliberate admitted wrong-code
controls. Add a deque holdout so the mechanism is not tailored to one alias.
Freeze separate same-representation resource identities and source-module cases
before relying on inference. Every emitted program still needs real Core
admission; projecting declarations does not replace its checker.

## Measure the whole change

Compare complete authored bindings and clients with the strongest direct Core
program. Count any mapping file or new declaration, the reachable source closure,
agent API/context retrieval and seeded repairs. Preserve failures and cost losses.
Then investigate repeated client-side outcome routing; removing an adapter is
only one step. No syntax, safety, speed, binary-size or token advantage follows
from the boundary inspection alone.
