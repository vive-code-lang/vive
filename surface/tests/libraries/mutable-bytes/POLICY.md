# Frozen example policy, before implementation

The interface file contains declarations only. The implementing agent owns the
Source program after the complete input freeze; the independent author supplies
manual byte/result expectations and checked Core controls separately.

`length`, `load`, `store` and `refuse` forward to the corresponding private
provider operation. Preserve the provider's exact ordinary Err code; no error
becomes success and no fallback code is invented. The provider's store validates
index and value before writing; its write-then-refuse writes then returns19.
The zero-refusal variant returns0 after that same write. The invalid-read variant
returns successful raw256, outside Byte, while retaining the same mutable root.

`ordered` evaluates two nested write-result operands left-to-right: store a at
index0, then store b at index0, propagating either Err unchanged. Feed the two
successful Byte values to an ordinary private scalar helper computing left*100
plus right. Final bytes discriminate evaluation order even when the scalar
formula alone cannot. A first refusal skips the second operation. A second
refusal retains the first successful write. This is finite program observation,
not a statement about physical store instruction counts.

`later` stores value at index, loads it back, then narrows guard to private
Small0..7, in that order. Propagate either provider Err unchanged. On success
return stored*100+loaded+small as Word0..65535. A later narrowing trap leaves the
write visible and both outer outputs unpublished. The invalid-read provider
traps at the read payload guard after a preceding successful write.

These examples use one whole edit root and scalar outcomes/helpers only. They
introduce no mutable windows, implicit readonly reborrow, capture, escape,
allocator, resource/record/host mix or transaction rollback.

Separate pre-full-freeze `fill` addition: iterate original indices0..<count,
calling store_byte(input,index,value) in order and propagating any Err unchanged.
After all stores succeed return Ok(count). Do not preflight count against length
or narrow value to Byte before the loop: zero count skips stores, and a later
out-of-bounds store retains earlier successful prefix writes. Count itself must
fit its declared domain; each provider store checks the actual byte bounds/value.
The implementing agent authors this Source body after the full input freeze.
