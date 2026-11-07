# Nominal receiver qualification

The same method call selected the exact implementation for a resource and the generic receiver implementation for a disposable value. This held after deleting the provider source and linking its package. Editing a private implementation to require ordering, or to leave a live value at return, made a previously accepted consumer fail its next warm check. A three-package case changed the bound on a public implementation supplied by a different package.

The checked graph and its proof were qualified at [84cca4196](https://github.com/vive-code-lang/vive/commit/84cca4196a27c04de2c597ae9eaac666fc5f8de9). Package dependency tracking and the public interface were qualified at [d613bf86e](https://github.com/vive-code-lang/vive/commit/d613bf86e98e7a44a9f9ddd4df96eb2e7d706096).

| Check on Apple M5 Max | Observed result |
| --- | --- |
| Saved receiver and bound cases | All 7 accepted and 16 refused as expected. Exact tuples took precedence in both declaration orders. |
| Mixed success and refusal payloads | 24 Reference results and 48 native results matched the independent expected values. |
| Projected keys and resource settlement | 522 Rust cases, 732 native schedules and 67 Reference probes matched. The native trace recorded 5,004 key releases and 4,983 resident releases in the expected order. |
| Surface scalar programs | All 391 passed Core admission, Reference, native `-O0` and native `-O2`, including the harness’s edit and mutation controls. |
| Surface public API | Interpreted and compiled queries reflected bound edits, omitted the receiver field for exact-only providers, hid private targets and rejected unknown targets, unknown types and malformed bindings. |
| Core proof and paired conformance | The audit checked 9,930 public theorem declarations with `propext`, `Quot.sound` and `Classical.choice`. The paired harness passed 234 fixtures, 23 bounded oracle inputs, 49 native storage programs and four Rust-host inputs. |
| Older package | A pre-receiver compiler at `ad51c3282` produced an exact-only package. With the provider source removed, the current consumer loaded it and returned 42 for input 31. |

Run `python3 core/bench/static-methods/check.py` for dispatch and custody, and `python3 core/tests/integration/packages/check.py` for source, archive and warm-cache behavior. The proof connects a reached receiver call to the specialized checked slot and its original disposal obligation. Native behavior was exercised separately with ordinary and sanitized executables.

Restore the original inputs, observed results and pre-receiver package with `python3 scripts/artifacts.py restore core-receiver-dispatch`. The vector buyer uses the saved projected-key provider from #57. [Qualification archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-receiver-dispatch-20261107.tar.gz)
