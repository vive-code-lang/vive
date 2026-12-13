# Owned word deque

The [typed client](lookup.vive) uses `std.owned_deque`. Its [lookup helper](ring.vive)
copies a borrowed word before returning, so the caller can edit the deque
and keep the old value.

```sh
./vive run surface/tests/stdlib/deque/lookup.vive run 5 11 22 77 --deny-allocation 1
./dev check surface --test component.test_std_deque component.test_std_deque_get
```

The first command denies growth of a full wrapped ring. It returns
`[1,4,4,4925552327]` for the growth refusal, length, capacity and
order of the four surviving items encoded in base 257.

The tests compare the eight [original histories](CASES.json) with Reference
results and native allocation and free events. Reference also checks
[reservation](../deque-reserve/application.vive), [indexed edits](../deque-edits/application.vive)
and [rotation, truncation and clearing](../deque-remainder/application.vive).
Each successful observation sets its assigned bit in the history's fourth
word. The test executable `collectionCases FILE --entry run INPUTS/DENIAL`
accepts comma-separated input words and an allocation attempt to refuse.
Use `-1` for no refusal.

## Draft packet

The ordinary `std.deque` module exposes eight existing checked Core operations.
This packet freezes eight independent histories for both-end order, power-of-two
capacity, wraparound, growth and refusal, scalar reuse and final release.
`CASES.json` defines complete expected outputs and physical allocation/free
observations before execution. `INPUTS.json` pins the vendor and real producer.

No compiler, Core, generic/owning-element or iterator permission is added.
Runtime qualification remains pending.
