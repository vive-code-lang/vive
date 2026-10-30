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
