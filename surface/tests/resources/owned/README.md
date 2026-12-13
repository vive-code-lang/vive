# Settle an acquired file on each exit

In [policy.vive](policy.vive), `run` acquires the opaque file from the
[provider](../exit-policy-foreign.vive). If `read(edit owner)` refuses,
`on fail` still has the file and closes it. `finish(move owner, work)`
consumes it and can report either error or both. The `argument` entry
narrows a later argument while the caller still holds the file. The
`mapped` entry passes the input scalars in reverse order around the owner.

From the repository root after `./dev build`, run

```sh
python3 -m unittest surface.tests.component.test_owned
python3 -m surface.tests.resources.owned.observe
```

The replay reads the original [13 policy cases](../exit-policy.json),
[eight later holdouts](holdouts.json) and [five mapping cases](mapping-cases.json).
Reference uses the [finite provider](../exit_policy_model.py) to compare
published words, faults and retained elements. The [C actor](../exit-policy-adapter.c)
observes the real open, read and close events, live files, finalization
counts and untouched outputs on refusal. A packet marked `trap`
expects a refused call with no publication. The native replay trusts
only the declaring provider and runs at O0, O2 and with ASan and UBSan.
The [handwritten Core control](../README.md#early-returns-and-modeled-traps)
uses the same actor and first thirteen cases.

## Original qualification

The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/resources/owned/README.md) gives the source freezes, both compiler matrices and the later holdouts. The [direct-owner report](../../../../docs/spec/results/surface-owner-direct.json) records the generated client's reference results and native events at its recorded revisions.

Two old drivers need their historical environment. At `6110b25923`, [replay.py](replay.py) reaches the [owner-public-parameter case](rejections.json) and receives `S_VISIBILITY` for a public signature exposing a private type. The frozen diagnostic is `S_RESOURCE`. [holdouts.py](holdouts.py) imports `Checked` from the retired Python frontend. Use the original revisions when reproducing those observations. For a new qualification, record the current diagnostic and provider alongside the independent expected events.
