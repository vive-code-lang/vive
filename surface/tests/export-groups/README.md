# Checked exports, one request

Use `emit-core-exports` to emit several distinct public entries from one checked Surface graph. Repeat `--entry` in the order you want the products listed. From the repository root after [building the developer tools](../../BUILDING.md), emit two functions and admit the first in Core.

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-exports surface/tests/export-groups/program.vive \
  --entry square --entry classify --output-dir "$scratch/separate"
core/.lake/build/bin/vive check "$scratch/separate/0-square.vive"
```

## One library, several entries

With `--bundle`, the compiler gives the entries distinct Core names and emits an importing module. Check that module to admit both procedures together. To build and call a shared library directly, use the [native group fixture](../build/library-group/README.md).

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-exports surface/tests/export-groups/program.vive \
  --entry square --entry classify --bundle --output-dir "$scratch/group"
core/.lake/build/bin/vive check "$scratch/group/exports.vive"
python3 -m unittest surface.tests.component.test_export_groups
```

## Products and completion

| File | What to inspect |
| --- | --- |
| `0-square.vive` | The first Core procedure. It is named `surface_export` for separate emission and `bundle_entry_0` in a bundle. |
| `0-square.map.json` | Locations in the authored source for the emitted procedure. |
| `manifest.json` | Ordered entry names, file paths, APIs, strategy and revision. The bundle also names its importing module. |

The [publisher](../../tools/export_groups.py) requires a new output directory. It checks the original graph again before linking the complete manifest. A directory left by an interrupted process can contain incomplete files. Look for `manifest.json` before consuming it. The manifest records `core_admission` as `not-run` because admission is the subsequent Core command.

## Qualified behavior

The [original plan](PLAN.md) and [recorded results](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/export-groups/README.md#qualified-behavior) compare single and grouped exports for the same inputs. The [view fixtures](views/README.md) cover read-only byte and word inputs. The [component tests](../component/test_export_groups.py) check the emitted API, map, source freshness and publication failures.

## Bundle qualification

The [bundle plan](BUNDLE_PLAN.md) and [recorded comparison](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/export-groups/README.md#bundle-qualification) cover helper privacy, duplicate entries and a deliberately wrong entry mapping. The [frontend cost study](COSTS.md) and [backend cost study](BACKEND_COSTS.md) identify the commands included in each timing.
