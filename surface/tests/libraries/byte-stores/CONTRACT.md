# Direct checked byte stores

Admit `input[index] = value;` only for an exact incoming normal builtin
`edit input:Bytes` root under existing whole-root/window/helper authority.
No stored descriptor, extra root, resource/host mixture, Words mutation, readonly
write or raw/internal-profile authority follows. Existing scalar assignments and
copyable snapshots retain their semantics. S0 already specifies indexed places;
this is a bounded implemented subset of that candidate grammar.

Evaluate the index exactly once, snapshot and check its independently determined
numeric domain, then evaluate and check the RHS exactly once. Only then attempt
Core bytes.store. Index/RHS helper effects therefore precede dynamic bounds and
byte-width admission. A failed store traps without writing that cell; prior
writes remain visible. Neither rollback, clamping nor truncation is allowed.
An earlier index-expression trap skips RHS evaluation. Existing explicit provider
Result refusal is a separate ordinary recoverable policy and is unchanged.

A direct integer position must fit unsigned word transport. A direct RHS integer
has the fixed destination-byte context and must lie in 0..255; wider dynamically
typed numeric domains remain eligible, with dynamic byte-width checks. Other
index/value expressions require their own independently determined numeric
domains, never a guessed nominal default. Bool, records, owners and views reject.

Freeze literal behavioral answers and Source before implementation. Exercise
both emit routes through real Core admission, Reference and O0/O3 C consumers,
checking final bytes, output publication and canaries. Keep original failures,
new Source failures, reused compatibility and informed additions distinct.
No Core source/ABI change, native theorem or performance/token claim is implied.
