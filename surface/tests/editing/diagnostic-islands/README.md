# Independent scalar return diagnostics

[The opt-in observer](../../../tools/diagnostic_islands.py) collects one real
Surface checker diagnostic per independent return body. It also reports the
ordinary whole-module checker result on the same captured input. It accepts
standalone modules containing declared numeric domains and explicitly typed
scalar functions with a single return. The default profile refuses calls.
Both profiles refuse imports, providers, effects, templates, and other
body forms. No production diagnostic path changes.

Every isolated check retains all declared domains and leaves the selected
function and its coordinates unchanged. Unselected functions are replaced
with same-width whitespace, keeping tabs and line endings. The tool reports
only actual S_NAME and S_TYPE diagnostics located in the selected return.
`expected` is the authored return contract. `blocked_ancestors` lists
operator sites from the return root toward the failing node; it does not
assign types to those nodes or imply that they have independent errors.
There is no partial evaluation, repair, edit authority, or Core admission.

With the current Surface driver built, from the repository root:

```sh
python3 -B -m surface.tools.diagnostic_islands MODULE.vive
python3 -B surface/tests/editing/diagnostic-islands/check.py
```

`--expect` refuses a mismatched input revision. A changed file identity,
bytes or canonical path during checking prevents publication of the report.
The regression includes independent repairs in either order and checks the
exact coordinates on a line shared with a function containing UTF-8, tabs,
and CRLF. The observer checks whole declarations, not new inference rules;
a later broadened profile needs an explicit dependency proof.

The November 27 check exited 0 with two independent diagnostics, four
repair/stability variants, opposing disk/overlay controls, five profile
fences, and the duplicate-name and stale-capture refusals. The CLI exits
were 0 and 2 for the positive and stale paths. This found two useful
fix locations before changing either declaration; it did not prove
that masking works for dependent declarations.

## One local scalar call

`--single-call` requires exactly one direct call between two distinct
functions in the same module. The call passes one caller parameter to an
explicitly typed one-parameter leaf. It refuses a shadowed callee name,
missing target, recursive call, second edge, and non-parameter actual.

If the leaf fails, the caller reports a `blocked` dependency with the
exact callee name and call site and its own `check_status` is `not-run`.
It does not repeat the leaf diagnostic or claim that any other part of
the caller's body passed. When the leaf passes, the observer checks an
overlay with both original declarations, not a substitute signature or
body. The caller reports `passed` or `failed` based on that check, with
its own error location when present. The other functions and ordinary
complete check keep their original reporting behavior.

```sh
python3 -B -m surface.tools.diagnostic_islands --single-call surface/tests/editing/diagnostic-islands/dependent.vive
python3 -B surface/tests/editing/diagnostic-islands/check.py
```

The matched November 28 runner exited 0. Both repair orders and an
unrelated edit preserved exact error ownership. A bare call showed
`not-run` even with no enclosing operator; a sibling name error and a
nominal caller error appeared only after the leaf passed. The
caller-plus-leaf check captured both complete original declarations,
kept a shadowing parameter valid, and refused a real same-length edit
between the leaf and caller checks. Three repaired Reference executions,
seven local-call fences, and the opt-in CLI passed.
