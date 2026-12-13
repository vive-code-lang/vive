# Count while a caller holds two vectors

The [shared caller](pair.vive) appends a donor to a receiver, drains
both and reuses the donor. Each vector remains live while a
[`for` helper](candidate/bag.vive) or a [`while` helper](control/bag.vive)
counts through a shared loan. `using` releases both on return or refusal.
[A second example](fences/count-two-owner-candidate.vive) holds a loan
and a fresh vector across a loop.

After building Vive, run both checks from the repository root.
The second needs the pinned Lean toolchain and a C compiler with
AddressSanitizer and UndefinedBehaviorSanitizer.

```sh
python3 -m unittest surface.tests.component.test_function_count_owner_limit
python3 surface/tests/iteration/function-count-owner-limit/check.py
```

The component tests reopen both exports, call the loan examples and
reject a taking formal whose owner remains live. The second command
replays [ten saved schedules](CASES.json) for each helper. They include
failed allocation, failed growth and a refused conversion with both
owners live. The native observer checks allocation sizes, final releases
and untouched outputs. Reference checks the values, allocation attempts
and remaining elements.

The [earlier experiment](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/iteration/function-count-owner-limit)
records the former numeric owner limits. Current checks track each
owner's custody.
