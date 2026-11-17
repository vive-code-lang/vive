# Private returned-call composition

Checked private Source stages can return calls to other checked private stages
with the same mapped stored-envelope contract. Each stage takes its original
formal once, preserves the exact nominal and supplies scalar extras. Existing
acyclic call admission and the global depth-12 limit apply; there is no leaf-only
rule or additional hop budget.

```vive
stage_middle(take held:Delivery,leaf_gate:Guard,wrapper_gate:Guard)->Delivery {
  wrapper_checked:Tiny := Tiny(wrapper_gate);
  return stage_leaf(held,leaf_gate);
}
```

The [frozen contract](CONTRACT.md) and [eight literal contexts](CASES.json) precede
implementation. Baseline `ee5ac2d4e` passes 12 expected statuses: eight control
Source/Core successes and four intended candidate refusals. Implementation/tools
`bd7b613d8` pass 27 focused methods, including separate cycle/depth controls.
The [receiver](check.py) at `71188affb` passes all 50 commands, 64 Reference and
128 native observations across eight cells: two treatments, two entries and
inline/shared modes, with O0/O2. Both Result words, trap sentinels and output
canaries match. All 16 libraries were closed and retired (262,144 allocated bytes).

The eight contexts reuse three normal/four guard stimuli plus one wrapper guard;
repeated modes/entries are not new independent histories. Native exact finalizer,
free, entry and OS counts remain unobserved. Public returns, provider factories,
constructor/alias/inferred result conventions and native owner ABI remain outside
this profile. The original S018 direct-call exclusion stays historical, with a
separate additive admission test. Earlier full regression pins remain distinct;
no fresh full, performance, token or whole-agent claim follows here.

[Verified evidence](../../../../docs/research/results/private-envelope-call-returns-linux-20261117.json) retains the original baseline/build/focused/runtime receipts and exact frozen inputs.
