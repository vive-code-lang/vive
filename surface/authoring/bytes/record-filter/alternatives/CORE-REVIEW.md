# Informed Core simplification — candidate, unrun

This candidate simplifies the independently authored Core control frozen in
`surface/authoring/bytes/record-filter/manual.vive` at Root's reported
`8c5e39726` admission checkpoint. The published file is untouched. No Source
client or generated Source Core was consulted. No import, execution, Git,
compiler, query, build, network or token measurement was performed.

The arguments concern every public word and every checked provider behavior
respecting the frozen input/output occupancy and read-only frame contracts,
not only B01–B16. The provider can return arbitrary selected words, ordinary
refusals or Faults; successful length need not be assumed truthful to prove
the removed numerical guards redundant. Raw foreign/native misbehavior outside
those contracts is not covered. These are manual source arguments, not a
machine-checked refinement theorem or a new blind control.

## Inductive bounds

The retained entry guard establishes a fixed natural word `r=records<=4`.
`records` is a marked value input; this body never assigns it or passes its
slot to a helper/provider. Its value is therefore unchanged during the loop.
Reading it directly is equivalent to reading the old private `limit` copy.

At each loop header the invariant is
`0 <= accepted <= index <= r <= 4`, with `0 <= sum <= 511`.
Initialization gives all zero. A body is entered only when `index<r`, hence
`index<=3`. A record refusal or trap/Fault exits, producing no backedge. Skip
leaves accepted/sum unchanged. Take adds one Byte to sum, retaining the511
guard, and increments accepted once. Thus the new accepted is at most
`index+1<=r<=4`. The shared latch increments index exactly once to at most r.
The invariant is restored. None of these increments can wrap a64-bit word.

Consequently `needed=2*r<=8`; at body entry `base=2*index<=6`, and the omitted
endpoint expression `base+2<=8`. Multiplication/addition cannot overflow. The
old needed/base/endpoint Pos16 guards and index/accepted Count4 guards always
pass. The unused `last` slot/computation and stable `limit` slot/copy can go.
This does not assume anything about the provider's size value or physical root:
the same checked `input[base,2]` call and its failure edge remain in the candidate.

## Closed helper results and copy removal

The unchanged `field` returns ordinary `(0,0)` for a provider refusal and
ordinary `(1,v)` only after checking `v<=255`. A rejected selected payload
returns Core false with vacant outputs. Provider Faults propagate separately.

Inspection of every ordinary `record` return gives exactly:
`(0,1)` for an unknown tag, `(0,2)` for a field refusal, `(1,0)` for Skip, or
`(2,v)` for Take with `v<=255`. This holds for arbitrary provider word values
because every selected byte passes through the unchanged `field` guard.
After excluding kinds0 and1, kind2 is guaranteed. On kind0, value is1 or2.
The old kind2 and Code2 guards therefore always pass. The candidate removes
them, merges the zero-work Skip jump directly into the real advance/continue
latch, and reuses `value` as the ordinary error code. The old `code` slot and
`set code value` copy are unnecessary; length/size refusal set value0/value2.
Public result masks/val markers, all helpers and provider calls stay unchanged.

The drops remain: selected field output before its false exit, reused status
before the second field call, and both record outputs before the next loop
call. The latter pair restores the required vacant actuals for the private
record output formals; scalar forgettability at return does not make those
call-entry checks optional.

## Effective guards retained

- `records<=4` still refuses every raw Count neighbor before a provider call.
- Selected `size<=16` remains before the length policy. Even though equality
  with needed would imply size<=8, deleting this earlier guard would turn a
  size17 into ordinary Err0 instead of a modeled trap.
- The selected Byte255 guard remains. Admitted provider output is a word;
  word256 must trap before tag policy, including on a value read. Constant
  Byte-to-Total widening is safe because255<=511, as in the original control.
- The sum511 guard remains; a legal trace200/200/200 reaches600 and must trap
  before accepted/index advancement or a fourth record call. Before that guard
  the sum is at most511+255=766, so word addition cannot wrap and mask it.
- Every probe entry, endpoint ordering and physical extent guard is unchanged.
  An empty valid view still reaches the ordinary read refusal. B12 still
  rejects before field entry. All ordinary Err0/1/2, skip/no-value-read,
  publication padding and Fault behavior follow the same branches.

The next `lean-core.vive` edition and the unchanged ordinary provider are ready for Root
review after the active hold. Fresh admission/complete snapshots and actual
Reference/native comparison remain required before adoption. Existing runtime
receipts keep their original source; they cannot be relabelled as this candidate.
No new Source guarantee, native theorem, runtime/token/compile-speed win or
unique-optimality claim follows. Eventual authored promotion should use a
Conventional Commit, for example
`refactor(surface): simplify handwritten byte-record control`.
