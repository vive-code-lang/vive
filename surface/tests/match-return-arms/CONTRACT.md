# Returning from a selected arm

In the [short](candidate.vive) and [indented](control.vive) forms, the
selected arm returns a value or refuses with `fail`. An unselected arm
cannot cause division by zero. The [nine histories](CASES.json) exercise
both exits, including a mode where only the error arm divides by zero.
Each unsuccessful native call must leave the caller's output untouched.

Compare [returning a match value](../returned-match/CONTRACT.md) and
[transferring an owner](OWNING-COMPOSITION.md). All three examples use the
[ordinary matching rules](../../SYNTAX.md#get-a-value-from-a-match).

After building Vive, run these commands from the repository root. The second
command needs the pinned Lake, a C compiler, and Linux for the file actor.

```sh
python3 -m unittest surface.tests.component.test_match_return_arms surface.tests.component.test_returned_match
work=$(mktemp -d)
python3 surface/tests/match-return-arms/runtime.py --output "$work/results"
```

The replay writes `report.json` under the output directory. It compares both
scalar forms and one owning client with independent expectations through
Reference and C at O0 and O2. Checked arithmetic in these examples refuses
without a machine fault. [Migrating draft source](../../../docs/migration.md#distinguish-refusal-from-a-trap)
explains the separate trap policy of the converted arithmetic.

The [original draft sources, measurements, and syntax controls](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/match-return-arms)
describe the braced grammar. Their recorded source locations and token counts
belong to that revision.
