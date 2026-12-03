# Scalar Result returns, forwarding and matching

`narrow` makes the return convention observable. For input 0 it returns `Err(21)`, for 3 it returns `Ok(3)`, and for 4 its conversion to `Small` traps. The first two calls publish a tag and a payload. The trap leaves both caller outputs untouched. [Source](returned.vive) · [Independent oracle](oracle.py) · [Result rules](../../spec/SPEC.md#s-result-001)

From the repository root, build the tools with `./dev build`. Inspect the entry, then check the current compiler's behavior across the four source families.

```sh
./surface/vive api surface/tests/results/returned.vive --entry narrow
python3 -m unittest surface.tests.component.test_results \
  surface.tests.component.test_matching surface.tests.component.test_result_locals
```

For runtime coverage, put Core's pinned `lake` on your path and use a C compiler with address and undefined-behavior sanitizers. The replay lowers each entry with inline and shared calls, checks the generated Core, then compares Reference and native O0, O2 and sanitized observations with the Python oracle. The report records each completed stage. Use a new output directory for each run. [Runner](replay.py) · [Build and test setup](../../TESTING.md)

```sh
work=$(mktemp -d)
python3 surface/tests/results/replay.py --suite returned --lake lake --cc gcc \
  --artifacts "$work/returned" --report "$work/returned.json"
```

The original `returned` corpus has 131 inputs frozen at `5358380`. It covers both payload domains, loops, invalid inputs and helper traps. The runner mutates an emitted tag to check that the oracle detects a wrong alternative and edits the source to verify that native output changes. [Recorded run](../../../docs/spec/results/surface-results.json) · [Handwritten Core control](../outcomes/README.md)

## Forwarding corpus

Use `--suite forwarded` when changing `return helper(args)`. The callee and caller must agree on the nominal type of each alternative. An invalid argument still traps when the selected helper branch ignores it. The 167 inputs were frozen at `214d826`. [Source](forwarded.vive) · [Oracle](forwarding_oracle.py) · [Recorded run](../../../docs/spec/results/surface-forwarding.json)

## Matching corpus

The 225 callable inputs and 16 standalone cases frozen at `ac5355c` cover exhaustive arms, payload binding, nested matches and transfers to an enclosing loop. A trap evaluating the scrutinee bypasses both arms. [Source](matched.vive) · [Oracle](matching_oracle.py) · [Recorded run](../../../docs/spec/results/surface-matching.json)

At `6110b259`, the original `--suite matched` replay reaches the last standalone input and stops with `S_INPUT`. The runner serializes a large word as a JSON number. The CLI requires a decimal string at that magnitude. Use the component command above for current source checks. [Standalone serialization](replay.py)

## Local composition corpus

The 225 callable inputs and 16 standalone cases frozen at `8bcdd07` check that a copy keeps its tag and payload after assignment to the original. A bound arm payload also survives reassignment of the matched variable. [Source](locals.vive) · [Oracle](local_oracle.py) · [Recorded run](../../../docs/spec/results/surface-locals.json)

At `6110b259`, `--suite locals` finishes the callable comparisons and stops when the mutation looks for `set v0 0` in the generated Core. To replay the nine separate cases added after implementation, use `--suite locals --holdouts-only`. They cover cross-variant assignment and disjoint payload domains. [Holdout source](local_holdouts.vive) · [Expected values](local_holdouts.json) · [Original study notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/results/README.md)
