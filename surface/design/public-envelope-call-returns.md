# Forward an owning result across modules

A forwarding helper can take an owning alternative and return the result of another visible helper directly. Here `w.WriteState` is the writer contract's public result type. The policy module `p` provides a relay that takes and returns that exact type. [Forwarding rule](../spec/SPEC.md#s-module-022) · [Complete module fixtures](../tests/modules/public-envelope-call-returns/sources.py)

```vive
pub forward(take held:w.WriteState,before:Guard,inner:p.Guard)->w.WriteState {
  checked:Tiny := Tiny(before);
  return p.relay(held,inner);
}
```

## Locate the owner at each call

- During `Tiny(before)`, `forward` owns `held`. A failed conversion runs cleanup for the active writer phase.
- At the call to `p.relay`, `held` transfers to the relay's `take` parameter. If its inner guard traps, the relay is responsible for cleanup.
- On success, the relay returns the stored alternative through `forward` to its caller. The caller can match it or pass it to a consuming helper. A trap in the caller after the return cleans up the returned owner.

A local private helper is visible within its own module. An imported helper must be public. Across the entire chain, `w.WriteState` retains the identity and finalizers from `w`. The compiler checks each resolved signature and transfer. Publishing the forwarding function makes it callable from Surface, and the native boundary has its own entry rules. [Module ownership](owning-module-contracts.md) · [Nested arguments](owning-call-arguments.md) · [Native boundary](../spec/SPEC.md#vc-013)

## Development checkpoint

The original fixture varied caller visibility (private or public) and relay location (local or imported). All four forms and a local two-stage chain reached Surface and Core admission. The public caller with an imported relay also ran through reference and native execution over six reused writer histories, including guards before, inside and after the relay. The separate argument study records helper-entry order explicitly. [Frozen contract](../tests/modules/public-envelope-call-returns/CONTRACT.md) · [Pinned qualification](../../docs/research/results/public-envelope-call-returns-linux-20261117.json) · [Argument trace](../tests/modules/owning-call-arguments/trace/CASES.json) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/public-envelope-call-returns.md)
