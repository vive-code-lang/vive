# Example policy frozen before Source implementation

Readonly Core prototypes are named sums, never new readonly Result prototypes.
Read={Err(Code),Ok(Byte)} and First={Err,Ok(Byte)} have declaration-order tags0/1.
A private Source read_value(view input:Bytes) helper matches Read explicitly and
returns builtin Result[Byte,Code], whose tags are Ok0/Err1. Preserve actual Code11.
The implementing agent authors all Source bodies after the independent freeze.

whole: store a at original index0, call read_value on the whole root, then store b
at original index0. Propagate store/read Err unchanged. Return Ok(read*100+b).
windowed: the same program, but read_value receives input[first..last]. Both
writes still use original root index0, so completed loans restore parent extent.
nested: after the first root write, pass input[first..last] into a readonly Source
helper that calls read_value on its own input[1..2]. Then write b at root index0.
Return Ok(read*100+b); both synchronous readonly helper boundaries are real.

recover: call read_value(input[first..last]); after either Ok or Err, store value
at root index0. If this store refuses, return its exact Err. Otherwise return the
original read result unchanged, including ordinary Code11. No rollback or hidden
error-to-success conversion occurs.

ordered: endpoints call an edit Source mark helper left-to-right. Left mark
stores value at root index0 then returns first. Right mark stores value+1 at root
index1, narrows guard to Small0..7, then returns last. Propagate any store Err;
selected values keep value+1 in Value. Only after both endpoints finish does
read_value receive that window. Its result is returned unchanged. Window failure
or the right endpoint's later guard trap retains completed writes, publishes no
result, and does not enter the readonly provider.

nullary: return first(input) directly, retaining caller edit while the actual
callee receives only bytes. First.Err is nullary and has declaration-order tag0;
First.Ok has tag1. This path must not bypass a readonly adapter on a bare root.

All loans are synchronous, one root per function, no stored descriptor/capture,
imports, record/resource/host/Words mix, mutable call from a readonly helper or
readonly Result prototype admission. Readonly means no writes through this loan,
not a deep snapshot. Fresh writable provider metadata must fail Source binding.
With stale/forged readonly facts for mutable-provider, Source admission alone
proves nothing: actual Core must reject the bytes-typed adapter before execution.
