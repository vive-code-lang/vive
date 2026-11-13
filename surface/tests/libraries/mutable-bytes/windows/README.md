# Checked mutable byte windows

```vive
pub direct(edit input:Bytes,first:Index,last:Index,index:Index,value:Value)
    ->Result[Byte,Code] {
    return store_byte(input[first..last],index,value);
}
```

An ephemeral half-open window can now fill a mutable Core prototype or Source
helper. Its capability stays writable and nonescaping; helper windows use real
checked Core frames. Nested indices are relative to the immediate parent. Both
ordinary exits restore that parent's descriptor while keeping completed writes.
[The full example](candidate.vive) follows the independently frozen
[policy](POLICY.md), [interfaces](entry-contract.vive) and [manual packet](CASES.json).

The compiler reuses existing endpoint typing, ordered snapshots and range guards.
Invalid geometry traps before provider entry; it does not manufacture a provider
Err. Endpoint effects remain, and failure skips later arguments. Exact provider
errors, later traps and successful zero remain distinct under Result Ok0/Err1.
The Source helper route falls back to shared frames for both requested modes;
those identical frames are not independent algorithms.

## Finite qualification

| Route | Reference | Native O0/O3 | Separate null/empty native |
| --- | ---: | ---: | ---: |
| Independent Core controls | 15 | 30 | 2 |
| Source inline request | 15 | 30 | 2 |
| Source shared request | 15 | 30 | 2 |

Fourteen main histories and one separately reused core_fill loop remain distinct.
Actual final bytes, payloads and output activity pass nested/repeated windows,
child-relative errors, parent extent after Ok/Err, invalid geometry, ordered
endpoint mutations, skipped later operands, write-then-Err and post-write traps.
The separate native null-backed zero-window check passes existing host rules.

Inputs freeze at `027f10347`; execution holds that HEAD plus the saved one-file
compiler patch. No Core build/refresh/adoption occurred. Captured tools keep
provenance distinct from the newly merged Core309 optimizer work. All60 binaries
retired962,176 logical bytes after their consumers; allocated blocks unmeasured.

The first runtime attempt had a harness category error: its new native null case
shared an N01 label with an old nonempty-overlap helper. Its partial receipts are
preserved; the corrected attempt changes only harness dispatch. Source's first
prepatch refusal is retained, and all six new Source methods pass after the
implementation without oracle changes. The older whole-root S03 window refusal
is [explicitly adopted](ADOPTION.json); the original parent packet stays intact.
All unrelated historical refusals keep their expectations.

Six Source methods pass in normal/optimized Python;82 mutable/readonly/count/
forwarding regressions and81 units pass. Paired D136/C147 preserves Core ABI,
source review and grammar. Separate public tools pass four histories/16 actual CLI calls at `72d28aae6`: all
nine APIs, helper context, physical body edit and stale refusal. No post-edit
runtime is claimed; complete token/performance costs remain open. [Retained evidence](EVIDENCE.md) restores1,070 verified release members; original
scratch remains intact. Stored or
returned descriptors, readonly reborrows, multiple roots, imports and host/
resource mixtures remain deferred; no general borrow, async or native theorem.
