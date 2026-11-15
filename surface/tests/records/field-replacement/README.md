# Replace a field, keep the snapshot

```vive
saved := value;
value.pair = Pair(value.pair.right,value.pair.left);
value.ready = !value.ready;
```

One-hop field replacement accepts exact numeric/Bool leaves and whole nested
copyable records in pure Source graphs. It evaluates and guards the complete RHS
before copying the selected field interval. Saved values and caller parameters
remain independent; other fields stay intact. Nested assignment paths and
resource/provider/host/view/operation graphs remain unsupported.

[Ten independent histories](CASES.json) were frozen at `37e3bfcfb` before code.
[Later static/fault controls](PLAN.json) preserve their separate chronology.
[Native qualification](QUALIFIED.json) at `62ba2527f` passes20Reference/40pointer/
40generated-value observations, four static refusals and both products of one
same-API wrong-field fault. All97 expected statuses match; runner/supervisor exit0,
162 compiled imports and exact tools remain stable. Affected89Source methods pass
normal/-O. The original N05 refusal and first51-method failures stay historical;
tests explicitly adopt the new admission without changing the frozen old packet.
Ten owned ELF files retired233,472 allocated bytes after all consumers finished.

The local incremental build association allows only the paired spec text changes
since the Core build. It is not a clean-room or native-correctness attestation.
[Raw132-member retention](../../../../docs/research/results/record-field-replacement-linux.json)
is verified after download, isolated restore and optimized saved inspection. Existing Core ABI, public schemas and standalone JSON
limits remain. No performance, token ratio or complete-deployment gain follows.
