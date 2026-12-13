# Keep three causes in one report

The [example](program.vive) combines the stored result of an operation
with the stored results of two cleanup calls. Each failure has its own
nominal domain. The three domains have the same range and a legitimate
cause can be 0. The selected alternative identifies which failures
occurred.

```sh
./vive run surface/tests/structured/three-causes/program.vive run 7 0 2 3
python3 -m unittest surface.tests.component.test_three_causes
CC=gcc python3 -m surface.tests.three_cause_cases
```

The example returns `All(0,2,3)`. The [observer](observer.vive)
encodes the alternative and ordered payload as four words, writing zero
for positions the selected case does not use. `projected` returns just
the second cleanup cause.

The replay checks all 32 [original rows](cases.json). Two additional
controls exchange the cleanup outputs and widen the last cause's
domain. Both changes alter the recorded behavior. Reference checks
status, values, faults and remaining elements. C checks an output
pointer and a returned struct at O0, O2 and with sanitizers. This
scalar fixture models no resource acquisitions.

The [draft packet](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/structured/three-causes)
records earlier limits on field count, owning outcomes and public
parameters. The current tests retain nominal, arity and range errors.
