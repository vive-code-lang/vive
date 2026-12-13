# Observe allocation before issuing a read permit

The [driver](provider-driver.vive.inc) reserves space for a single word
inside a copy of the provider module. Only that module can issue
`Ready`. The [typed client](../../../../../core/bench/resource/owned-read/retire.vive)
consumes it and returns the terminal tag. The driver publishes 73 on
stock success and refuses on terminal failure.

The independent [C caller](host.c) and [allocation hooks](hooks.h)
check the scalar result or unchanged `0xbadc0ffee` sentinel, one
allocation attempt and exactly one release on a successful allocation.
The three generations, two terminal policies and two allocation
policies yield 12 calls in each engine. A denied allocation precedes
permit issuance. A terminal refusal consumes the permit.

Run the [terminal tests](../../../component/test_operation_units.py)
from the repository root.

```sh
CC=clang python3 -m unittest surface.tests.component.test_operation_units
```

Use `CC` and `CFLAGS` to change the C profile for the independent
caller. The suite also checks private issuer and helper access,
omission of the terminal and attempted native export of the owning
entry.

## Earlier control

The [original hand-Core sources and caller](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/retire/peer)
were supplied independently after the Surface expectations were frozen.
The original run used Core tools at
`1548b8f5cce3add66d98e947f28b45600d8f798e`, GCC 13 and Clang 18.
The C caller and hooks are unchanged. These are scripted observations
of allocation and cleanup.
