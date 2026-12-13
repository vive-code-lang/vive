# Returning a delivery through private helpers

The [receiver](receive.vive) issues a delivery, which can hold a ticket.
`relay` returns the owning variant directly. `outer` forwards the result
of a call to `middle`. If any gate refuses while a helper holds the
delivery, that helper settles the ticket. The selected `Granted` arm on
success reads the byte from the ticket.

```sh
./vive run surface/tests/modules/private-envelope-returns/receive.vive receive_chain 1 42 0 0 0
python3 -m unittest surface.tests.component.test_private_envelope_returns
python3 -m surface.tests.envelope_cases
```

The example returns `[0,42]`. A refused allocation produces a successful
denial with `[0,7]`. A gate of 1 refuses the call. The replay uses nine
direct cases and eight [call cases](../private-envelope-call-returns/CASES.json)
with two chains. [Trace a refusal through the chain](../private-envelope-call-returns/README.md)
to see which helper settles the ticket. Reference checks results, faults
and remaining elements.
C checks both the output-pointer and returned-struct layouts at O0, O2 and
with address and undefined-behavior sanitizers. It also runs the
[imported writer cases](../public-envelope-returns/README.md).

## Earlier qualification

The following notes describe the [original draft and runner](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/private-envelope-returns).

A private helper can validate scalar inputs and return its exact stored envelope
without unpacking it. The explicit result and taken formal share the same mapped
private nominal; ordinary ownership checks transfer custody to the caller.

```vive
relay_delivery(take held:Delivery,gate:Guard)->Delivery {
  checked:Tiny := Tiny(gate);
  return held;
}
```

[S-MODULE-018](../../../spec/SPEC.md#s-module-018) defines the bounded profile.
The frozen [contract](CONTRACT.md), source recipes and expected values predate
implementation. Their original "unimplemented" status is historical.

The baseline at `8f9c76005` passes six expected command statuses: both control
Source/Core paths admit, while both candidates refuse the original scalar-output
gate. Implementation and all five tools at `f3ba2aeab` pass 23 focused methods.
The [runtime receiver](check.py) at `df50ab3a5` passes 26 commands, 36 Reference
and 72 native observations across four cells, inline/shared calls and O0/O2.
Nine contexts reuse three normal stimuli plus six helper/caller guard placements.
Both Result words, trap sentinels and output canaries match. All eight owned
libraries were closed and retired (131,072 allocated bytes).

Native finalizer/free counts, helper-entry timing and OS effects are unobserved.
This adds no public owning return, constructor, inferred result, alias/direct-call
return convention or native owner ABI. The earlier full 2,843-test checkpoint
belongs to `87b71c89c`, before this feature; no fresh full, performance, deployment
or whole-agent token claim follows from this gate.

[Verified retained evidence](../../../../docs/research/results/private-envelope-returns-linux-20261117.json) contains the original baseline, build, focused and runtime receipts.
