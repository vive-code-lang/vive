# Forward a ticket through private calls

In the [receiver](../private-envelope-returns/receive.vive), `outer`
passes the delivery to `middle`. The two calls in `middle` use the
same type for the argument and the return value.

```vive
fn middle(take held:Delivery, leaf wrapper:Gate):Delivery
  returned := relay(move held, wrapper)?
  return relay(move returned, leaf)?
```

If `wrapper` refuses, the first call settles the delivery and the
second never runs. If `leaf` refuses, the second call settles what the
first one returned. Each successful call transfers ownership to its
caller.

```sh
./vive run surface/tests/modules/private-envelope-returns/receive.vive receive_chain 1 42 0 0 0
./vive run surface/tests/modules/private-envelope-returns/receive.vive receive_chain 1 42 1 0 0
./vive run surface/tests/modules/private-envelope-returns/receive.vive receive_chain 1 42 0 1 0
```

The first run returns `[0,42]`. Each of the next two reports
`{"status":"err","result":null}`. The [replay](../private-envelope-returns/README.md)
compares both chains with the [eight original cases](CASES.json).

## Earlier qualification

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
