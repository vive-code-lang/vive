# Inspect the retained data gates

[summary.json](summary.json) keeps the frame and encoding producers separate.
All 88 regular release members were downloaded, standard-restored and checked
against their exact byte/mode/hash inventory. Root's original/restored saved
inspections pass in normal and optimized Python without replaying either producer.

```sh
python3 scripts/artifacts.py restore late-frame-encoding --from release
python3 -I -S -B surface/tests/context/scope-origins/captured/late/frames/check_saved.py \
  --root "$PWD/.research-cache/evidence/pattern-in-scope/late-frame-encoding-20261108" \
  --manifest-blob 9aa9a7ff86b9520250a61f499faa0ca17675581b
```

The standalone reader checks only saved bytes, reports and approved decoded
source data. It does not execute retained recipe, encoder, receiver, worker or
language code. Add `-O` for the optimized-Python saved inspection.

The packet retains the original raw streams, source/oracles and the first data
assembly error as preparation history. Frame invocation/exits are labeled
post-run Root attestations; no captured invocation or per-case transcript was
invented. Restored identities are new. The separate actual sixteen-worker run
at `414436956` has its own saved-review and retention gate.

[Private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05).
This finite data qualification changes neither language specification, Core ABI,
public custody/edit authority nor the whole-agent token target.
