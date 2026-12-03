# Surface checkpoint history

To pick up an open task, start at the [current checkpoint](../STATE.md).
Use this index when a past report names a field that has since left
[`PROGRESS.json`](../PROGRESS.json), or when you need the instructions as
they stood at a particular revision. A checkpoint can describe several runs.
Follow the qualification link inside it to find each run’s producing source,
compiler build, observed result and original failures.

## Recover a field

Choose a snapshot below and open its JSON. To search by field name, inspect
`history` in the current JSON. `archived_top_level_keys` and
`archived_active_work_keys` refer to the first snapshot at `history.revision`.
Later entries appear in `additional_snapshots`, `active_work_archive` and
`active_work_checkpoints` with their own revisions.

For example, to read the case counts, receipts and limitations for returned
matches, run this from the repository root with Git and Python 3. In a shallow
checkout, use the JSON link below or fetch the full revision first with
`git fetch origin "$rev"` after setting `rev`.

```sh
rev=10721fd8276e34cddd4aa508f1fd1ec2d7238a0a
git show "${rev}:surface/PROGRESS.json" | python3 -c '
import json, sys
case = json.load(sys.stdin)["active_work"]["returned_match"]
print(json.dumps(case, indent=2))
'
```

Use `git show "${rev}:surface/STATE.md"` for the narrative. Read its “next”
instructions in the context of that date. To recover a raw receipt stored
outside Git, use the [artifact guide](../../docs/artifacts/README.md).

## Collection and package checkpoints

| Topic | Checkpoint | Files at that revision |
| --- | --- | --- |
| Count iteration, resource composition and collection qualification | `6110b2592` | [JSON](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/STATE.md) |
| S025 and the 3,016-test accumulated run | `af7edb5c3` | [JSON](https://github.com/vive-code-lang/vive/blob/af7edb5c37bc5426b55bdb72f9912af382400b7a/surface/PROGRESS.json) |
| Ordering library and peer integration | `f17aee1da` | [JSON](https://github.com/vive-code-lang/vive/blob/f17aee1daa98e0150d0cfd265ca08d0f3117a2c4/surface/PROGRESS.json) |
| Numeric predicates returning Bool | `1e12bbf04` | [JSON](https://github.com/vive-code-lang/vive/blob/1e12bbf0422da9ca5acc51e40f8e6480a1922320/surface/PROGRESS.json) |
| Intrinsic Bool package auxiliaries | `08f4d5362` | [JSON](https://github.com/vive-code-lang/vive/blob/08f4d5362bd4aa29453bbe6e67374dd36bc89db4/surface/PROGRESS.json) |
| Package signatures, effects and indexed documents | `d1ca3389c` | [JSON](https://github.com/vive-code-lang/vive/blob/d1ca3389c6986478a377379329db98eed86a9244/surface/PROGRESS.json) |

## Completed context through returned-match qualification

| Topic | Checkpoint | Files at that revision |
| --- | --- | --- |
| S018 site eligibility, native consumer freshness and peer intake | `f6fba125a` | [JSON](https://github.com/vive-code-lang/vive/blob/f6fba125aacc7475566da9dd2f1879ec5fb1f2b8/surface/PROGRESS.json) |
| S017 helper qualification in `active_work.independent_scalar_match` | `87d0908a3` | [JSON](https://github.com/vive-code-lang/vive/blob/87d0908a39adfe23f95e67661edc60f6acde6a4b/surface/PROGRESS.json) |
| Result templates in `active_work.numeric_template_matches` | `1bfd70a75` | [JSON](https://github.com/vive-code-lang/vive/blob/1bfd70a7543ac87bc49eedd80d312fe6d90437f0/surface/PROGRESS.json) |
| Scalar joins in `active_work.scalar_match_value` | `51b013ff8` | [JSON](https://github.com/vive-code-lang/vive/blob/51b013ff8de5166dce2adfc134f9fa435627e053/surface/PROGRESS.json) |
| Completed `active_work.returned_match` | `10721fd82` | [JSON](https://github.com/vive-code-lang/vive/blob/10721fd8276e34cddd4aa508f1fd1ec2d7238a0a/surface/PROGRESS.json) |
| Complete earlier `active_work` through returned matches | `da63b3f91` | [JSON](https://github.com/vive-code-lang/vive/blob/da63b3f91a44b6cf33d8a93fa37c28d347cf081f/surface/PROGRESS.json) |

## Earlier compiler and recovery records

| Topic | Checkpoint | Files at that revision |
| --- | --- | --- |
| Owning products, results and tasks | `432bf8f4c` | [JSON](https://github.com/vive-code-lang/vive/blob/432bf8f4cbef1dbba0e70eba2443fc1b9bd8d07a/surface/PROGRESS.json) |
| Wrappers before record metadata | `45fbe5010` | [JSON](https://github.com/vive-code-lang/vive/blob/45fbe5010aa380b96b5f4ade3dc991b0713e7c80/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/45fbe5010aa380b96b5f4ade3dc991b0713e7c80/surface/STATE.md), [handover](https://github.com/vive-code-lang/vive/blob/45fbe5010aa380b96b5f4ade3dc991b0713e7c80/HANDOVER.md) |
| Inference, records, providers and native runs before field scopes | `298021fcd` | [JSON](https://github.com/vive-code-lang/vive/blob/298021fcdc76cabc25b93283b59524a3b14f4d86/surface/PROGRESS.json) |
| Native libraries and providers, issues #377–408 | `3bb5b8990` | [JSON](https://github.com/vive-code-lang/vive/blob/3bb5b899005f4725195e1c880a08ac36befc3195/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/3bb5b899005f4725195e1c880a08ac36befc3195/surface/STATE.md), [handover](https://github.com/vive-code-lang/vive/blob/3bb5b899005f4725195e1c880a08ac36befc3195/HANDOVER.md) |
| Work preceding word search, issues #366–376 | `4407ed186` | [JSON](https://github.com/vive-code-lang/vive/blob/4407ed1864d05533d204fd4c7fa597e2c2f707e8/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/4407ed1864d05533d204fd4c7fa597e2c2f707e8/surface/STATE.md), [handover](https://github.com/vive-code-lang/vive/blob/4407ed1864d05533d204fd4c7fa597e2c2f707e8/HANDOVER.md) |
| Core 115, recovery patterns, late workers and custody | `2b1c6898e` | [JSON](https://github.com/vive-code-lang/vive/blob/2b1c6898e07a044fd93dc64ef34be2336d3194f0/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/2b1c6898e07a044fd93dc64ef34be2336d3194f0/surface/STATE.md) |
| Source captures and faults before the Core 114 refresh | `79b25f4ed` | [JSON](https://github.com/vive-code-lang/vive/blob/79b25f4edbeae3f8d0c5ec054111080b4f2653eb/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/79b25f4edbeae3f8d0c5ec054111080b4f2653eb/surface/STATE.md) |
| Facts, edits, byte records and counts | `ce8f67934` | [JSON](https://github.com/vive-code-lang/vive/blob/ce8f679340fcfc4578ff39afe102248c9376bd9c/surface/PROGRESS.json) |
| Runtime, REAL, corruption and editor checks | `b204a11ff` | [JSON](https://github.com/vive-code-lang/vive/blob/b204a11ff2adc376070204861ae0463a942cfa23/surface/PROGRESS.json) |
| Counts, resources, captured tools, installed compiler and Core intake | `feb22521a` | [JSON](https://github.com/vive-code-lang/vive/blob/feb22521a046de653af2b40b07ae99c2afac737b/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/feb22521a046de653af2b40b07ae99c2afac737b/surface/STATE.md) |
| First archive of top-level fields and nested qualifications | `3f0b0e046` | [JSON](https://github.com/vive-code-lang/vive/blob/3f0b0e0466cb2fa91d2ae91bb3a2b265781f7145/surface/PROGRESS.json), [state](https://github.com/vive-code-lang/vive/blob/3f0b0e0466cb2fa91d2ae91bb3a2b265781f7145/surface/STATE.md) |

## Retire a checkpoint

When replacing a completed task in the [live state](../STATE.md), link its
qualification guide from the owning module. If you retire fields that a reader
may need, record their names and the last revision containing them under
`history` in [the JSON](../PROGRESS.json). Link that revision here and try
retrieving a retired field by its original path. Keep each run’s source and
tool pins, independent fixtures and raw observations with its own evidence.
