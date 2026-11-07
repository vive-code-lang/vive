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

## Caller-visible requirements

Contract 113 qualifies a generic receiver whose implementation forwards to a client method. A direct call and an extra private forwarding call both publish `observe<P,T>` and return 42. When an exact override can win, the public declaration names the wrapper to check at concrete admission. Both forms return 99 for the override even with the fallback binding absent. A lexical query in the defining module can name the private method. Repeating one type parameter across two argument positions rules out an override that demands different types. [Checked fixture](../../tests/integration/requirements/receiver.vive)

On Apple M5 Max, Surface’s compiled and interpreted queries returned the same declarations for all five fixture procedures and all four public vector policies. The three private vector marker types disappeared from the selected public results. Five native calls returned the expected values from source and from a prebuilt package in separate empty caches after deleting its source. Both configurations refused the missing client binding. Seven C exports were byte-identical to the original compiler, including projected-key and mutable-resident vector clients.

Median whole-process declaration time over 25 alternating pairs was 12.13 ms before and 12.20 ms after for the vector policy module, 10.74 and 10.77 ms for ordinary vectors, and 10.21 and 10.18 ms for the forwarding fixture. These clocks include process startup. Run `python3 core/tests/integration/requirements/check.py` for the interface and execution controls. [Producing revision](https://github.com/vive-code-lang/vive/commit/a7e100579dfa0df24275c22d5d492b2377591368) · [Queries, package observations and timing samples](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-caller-requirements-20261107-portable.tar.gz)

A separate issue records a valid held-owner call that the current checker refuses after adding a generic forwarding layer. Its non-faulting and faulting controls concern concrete admission. [Selected fault effects](https://github.com/vive-code-lang/vive/issues/323)

## Conditional disposal across calls

Contract 114 checks whether the selected callback can fault while a caller still owns a resident. A ticket holds 41 and the Fast policy returns 7. The checker keeps the callback and its type arguments attached to the disposal duty through private or public forwarding. An explicit drop still requires a disposer on its own.

| Caller holding the ticket | Contract 113 Fast, M5 | Contract 114 Fast, M5 and Xeon | Contract 114 Risk, M5 and Xeon |
| --- | --- | --- | --- |
| Direct call | 48 | 48 | Rejected before execution |
| Generic resident type | Rejected | 48 | Rejected before execution |
| Fixed ticket in a generic procedure | Rejected | 48 | Rejected before execution |

All 18 check, Reference, and C-export outcomes agreed across Apple M5 Max and Xeon Platinum 8573C. The admitted C exports ran on each host. The independent held-out case put the ticket inside another record and held it across two separately selected calls. Either Risk argument caused refusal. Two Fast arguments returned 48. Source and source-removed native packages also returned 48 on both hosts and rejected Risk. On M5, a contract-113 package and a current package each handled provider-defined and client-defined policies, including a successful rebuild after a refused one.

A public `ifFault` names the callable whose effect determines the duty. A private condition names the enclosing public application through `selectedCall`. Both Surface query engines preserved the expected public JSON and the distinction between the external and lexical views. Core admitted the concrete clients. [Expected public JSON](conditional-duties.json) · [Source controls](effects.vive) · [Package consumer](../../tests/integration/packages/held-callback.vive)

The Lean proofs start from the checker’s recorded effect and live slots. They connect a conditional site to the solved requirement graph, retain an open condition through substitution, discharge a safe selection and require disposal when a selection can fault. A closed caller with an unresolved condition still needs a disposer. The C emitter, host calls and C compiler retain their separate trust boundaries. [Requirement proofs](../../Vive/Core/Requirements/Closure.lean) · [Closed-caller unwind proof](../../Vive/Core/Disposal/Unwind.lean)

On M5, median declaration time for the vector policy module was 12.99 ms before and 12.66 ms after. The complete DefraDB request C export took 52.90 and 51.89 ms. Each clock includes process startup across 25 alternating pairs. Three existing C exports were byte-identical, including both mandatory vector policies. All 19 retained vector tables matched and all 18 custody refusals passed. The Linux native suite matched 48 raw-machine runs, rejected nine invalid sources and exercised pthread and allocator failures.

Run `python3 core/bench/static-methods/check.py` and `python3 core/tests/integration/packages/check.py` for the current implementation. Restore the original outputs and the pre-change arm64 package with `python3 scripts/artifacts.py restore core-selected-fault-disposal --from release`. [Compiler commit](https://github.com/vive-code-lang/vive/commit/37c12237e7ded1a9f796651351767a4795188613) · [Linux and package qualification revision](https://github.com/vive-code-lang/vive/commit/8b550bd519eb06d3e2a96e5f861083b89399fda4) · [Private evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-selected-fault-disposal-20261107.tar.gz)
