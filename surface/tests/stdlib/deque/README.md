# Owned word deque

The ordinary `std.deque` module exposes eight existing checked Core operations.
This packet freezes eight independent histories for both-end order, power-of-two
capacity, wraparound, growth and refusal, scalar reuse and final release.
`CASES.json` defines complete expected outputs and physical allocation/free
observations before execution. `INPUTS.json` pins the vendor and real producer.

No compiler, Core, generic/owning-element or iterator permission is added.
Runtime qualification remains pending.
