# One-call read-only byte reborrows

Candidate after mutable windows `bf1030f1c`. Reuse ordinary calls and existing
whole/window byte arguments. No new keyword, global type unification, descriptor
value, allocator or runtime is selected.

## Authority and checked boundary

Keep the parent binding `MutableBytesType`/edit unchanged. Only a checked actual
argument to a view Bytes formal receives a fresh readonly Bytes fact. After the
synchronous call, the caller may write again. Readonly-to-edit remains refused.
Keep one root per function and one standalone module; no imports, resources,
records, host/Words mixtures, stored aliases, captures or escaping descriptors.
Allow functions with view and edit signatures in the same bounded graph only
under these exact call rules. Existing pure-readonly programs/fingerprints stay.

A semantic argument fact is insufficient. EVERY mutable-to-readonly provider
call MUST cross an actual bytes-typed retained-carrier adapter, including bare
roots and nullary Err outcomes. Every Source-helper downgrade MUST cross a
checked readonly helper frame, including whole-root arguments. Existing Core
argument preparation projects the readonly descriptor and restores the parent's
capability/extent on either ordinary exit; never substitute the mutable slot into
a helper body or call the provider directly merely because metadata says bytes.

This physical boundary is essential for final Core admission: stale/forged
metadata claiming readonly must not let an actual writable Core provider accept
the backing mutbytes slot. Its bytes-typed adapter body must instead be refused.
Fresh metadata carrier/retention checks remain independently required. Reading
metadata grants no new execution authority or proof of arbitrary Python objects.

## Existing outcomes and effects

Preserve the current readonly provider limitation: named scalar Ok/Err outcomes,
not newly supported readonly Result prototypes. Named sums keep declaration-order
tags; builtin Result remains Ok0/Err1. A Source helper may translate explicitly
under its declared contract. No invented provider error or implicit code mapping.

Readonly means no writes through that loan, not a deep snapshot of backing data.
Evaluate endpoints/other arguments in existing source order before entering the
call; writes already performed remain visible. Invalid windows trap before
provider entry, ordinary Err preserves its exact data, and completed writes are
not rolled back. Existing mutable-window/whole-root frame rules still apply.

## Independent freeze before implementation

Freeze manual payload/final-byte observations and independent Core controls for
write-read-write, whole/window/helper/nested loans, parent extent and edit access
after Ok/Err, empty/null windows, ordered endpoint effects and later traps.
Separately freeze actual writable-provider controls with readonly captured facts:
Source admission alone is insufficient; final Core MUST refuse the adapter.
Also refuse a readonly helper attempting a mutable call and all stored/escaping/
multiple-root cases. Preserve original deferred mixed-access refusals and record
intentional adoption rather than editing their frozen packets.

Run actual Core controls before Source candidates with both requested routes,
retaining exact tools and first failures. Public APIs/context must keep caller
edit and callee view; tools/edits/costs are separate gates. Review both specs and
shared contracts. No Core implementation, ABI/default change, general lifetime
or native proof, performance/deployment or whole-agent2x claim is implied.
