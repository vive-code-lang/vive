# Provider-bound transaction controls

Freeze these added cases before their receiver. They extend, rather than replace,
the ordinary editor's process/crash tests and the provider snapshot controls.
Use the real Core snapshot query in the integration replay. Expected behavior is
file-level and independent of emitted instruction layout.

| Case | Required observation |
| --- | --- |
| Root resource module calls an imported pure helper | A root-body edit succeeds; imported source stays byte-identical |
| Imported helper's private body changes with unchanged public API | The old combined revision refuses; root source stays unchanged |
| An unused loaded Surface dependency changes | The old revision refuses |
| Surface import target retargets to identical bytes | Canonical source identity changes; refuse the stale revision; no imported-body write is permitted |
| Imported dependency changes during candidate validation | Refuse before root replacement; remove the temporary file |
| Two writer processes use the same combined revision | Exactly one succeeds, the other returns `E_STALE`; no mixed body |
| Process exits immediately before replace | Original bytes survive; an abandoned temporary may remain |
| Directory fsync fails after replace | Return applied/unconfirmed; accepted source is already visible |

The resource test imports only a pure helper. Importing failure-scope markers
remains unsupported. The known noncooperating final-check race is not a passing
compare-and-swap guarantee. These tests do not certify a multi-file transaction,
distributed locking, Windows behavior or native resource execution; that last
scope is covered separately by the physical-file holdout.

Use public `Seed` and `Code` domains in the importing root's public signature,
as the existing module contract requires. A first fixture sketch omitted these
modifiers and was correctly rejected with `S_VISIBILITY`; that refusal is not
an editor defect and must not be relaxed for the new test.

The [real-provider receiver](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/editing/provider-snapshot/transactions.py) passes nine controls at clean
`107275c2`, including both body and unused-domain changes with equal public API,
equal-byte import retargets, a staged import change, imported-body refusal,
competing writers, abrupt exit and failed post-publication directory sync.
[Receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/transactions.json)
record the winner and each expected boundary. The first development harness
missed an exception import; that setup failure remains a failed preflight, not
a changed behavior expectation.

```sh
.venv/bin/python surface/tests/editing/provider-snapshot/transactions.py \
  --lake /path/to/pinned/lake --artifacts /tmp/vive-edit-transactions
```

Use a fresh artifact directory. Core declaration dependencies are refreshed by
the snapshot query; this test runs no generated native artifact. The repaired
inspector's separate transitive-provider holdout is documented
[here](inspection-retarget/README.md).
