# Host field captures

A `view` binding selects a borrowed host record or slice once. Reading a
field through that binding still calls the host getter each time. Selecting
the same field again can produce a different descriptor.

In [selected](candidate.vive), the first read of `store.rows` supplies the
captured slice. A later read selects another slice. In the control where the host
changes, the earlier value is 2 and the later value is 7, so the result is
7 + 7 + 2 = 16. The [indexed cases](indexed/README.md) also cover a getter
whose result changes between reads of a single captured row.

## Run the controls

Build the Vive tools and run these commands from the repository root.

```sh
python3 -m unittest surface.tests.component.test_host_captures surface.tests.component.test_indexed_host_captures
python3 surface/tests/host-fields/captures/runtime.py
```

The first command replays the [authored values and refusals](CASES.json)
against Surface, emitted Core, [accessor calls](accessor.vive) and
[handwritten Core](direct-core.vive). It also checks selection through
nested records, text and local copies, plus scope and schema errors.

The second command uses the [Rust export tool](../../../../core/tools/rust_host.py).
Across both suites it checks 98 histories at each of two boundaries, the
safe Rust call and the raw C return. The [observer](indexed/observer.rs.in)
records getter order and checks that refusal leaves the inactive word zero.
Captures and handwritten Core share the authored getter histories. The
accessor control repeats selection, so its comparison uses static values.
Builds and drivers live in a temporary directory.

The [November 12 evidence](EVIDENCE-20261112.md) and
[original guide and producers](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/host-fields/captures)
describe the earlier profile requiring captures at function entry. Its rejection recipes and
diagnostic codes in `CASES.json` belong to that profile. The current tests
exercise local copies, rebinding, nested scopes and checked record arguments.
