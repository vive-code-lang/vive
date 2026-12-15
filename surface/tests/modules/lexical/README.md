# Calls and constructors with the same name

The [units module](units.vive) has a private function named `Ok`. In `wrapped`, the return type is `Result<N,E>`. In `Result.Ok(Ok(n)?)`, the inner call increments `n` and the outer constructor packages that value. [Another module](domaincase.vive) uses `Ok` for a numeric domain. The [client](entry.vive) and its [counterpart without local helpers](clean.vive) must agree on all [60 literal cases](cases.json).

From the repository root, run `python3 -m unittest surface.tests.component.test_module_lexical`. For the Reference and native checks, use [the module replay](../README.md#replay-reference-and-native-behavior) with `--corpus lexical`. The [authored observer](observe.vive) reads the tag and payload. The original [C observer](../observer.c) checks both output sentinels on refusal. The replay also checks [two lookup errors and a private helper edit](lookup.json). The edit changes `next(2)` from `Ok(3)` to `Ok(2)` while the public declaration stays the same.

## Retained draft evidence

The [draft sources and replay](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/lexical) used braced declarations and two lowering strategies. The [original rejection packet](rejections.json) records their diagnostics.

The repair in `892d0d9e` passes [the retained full-flow replay](../../../../docs/spec/results/surface-module-lexical.json)
at source `faaeaf2e`, using Core tools built from `9a2dd5ea`. Each compiler runs
240 Reference and 720 native observations across both roots and strategies,
with O0/O2 and ASan/UBSan. Two source refusals and an admitted wrong-private-helper
mutation remain independent controls. All 240 sanitizer case-run stderr files
per compiler are empty; compiler/export streams are separate. These are finite
regressions, not a general native-correctness proof.
