# Independent scalar return diagnostics

[The opt-in observer](../../../tools/diagnostic_islands.py) collects one real
Surface checker diagnostic per independent return body. It also reports the
ordinary whole-module checker result on the same captured input. It accepts
standalone modules containing declared numeric domains and explicitly typed
scalar functions with a single return. It refuses imports, providers, calls,
effects, templates, and any other body form. No production diagnostic path
changes.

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
