# Recovery with existing propagation

This informed candidate replaces the recovery branch's explicit close match with
ordinary `?` propagation. It introduces no syntax, domain, provider or Core change.
The original candidate and its independent histories remain unchanged. These new
source objects are **unrun**: ordinary admission, complete interfaces and runtime
guard preservation still need qualification after the current origin-fault gate.

```vive
if work_code != 0 { return Err(work_code); }
done := close_reader(h)?;
return Ok(0);
```

The intended behavior remains: preserve nonzero work errors under `keep`; recover
zero only after one successful consuming close; propagate a refused close,
including `Err(0)`. The close's selected `Done` and `Code` payloads must still be
validated after consumption. An unused `done` binding never permits malformed
`Done(1)` or a second cleanup. All ordinary-success code, surrounding functions,
public contracts and the separate shadow neighbor remain unchanged.

`A.body` is spliced only into the original main and wrapper9 workers. Their exact
source objects are inventoried in `selection.json`. Reuse the original frozen
`HISTORIES.json` and `ADDENDUM.json` literals, not outputs learned from this body.
The unchanged shadow neighbor keeps its historical evidence; it is not a new
observation of this candidate.

The offline screen uses installed tiktoken 0.12.0 with cached `cl100k_base` and
`o200k_base` encodings. It denies network and subprocess calls, installs nothing
and imports no compiler. Both encodings reduce the worker body from 82 to 62
tokens. In the main whole-client-plus-provider frame the counts are 528→508
against 842 factored handwritten Core tokens (`cl100k`), and 532→512 against
843 (`o200k`). Both ratios remain above 0.50. The provider is charged equally;
Core is the existing admitted, shared-settlement control, not generated expansion.

```sh
.venv/bin/python -B surface/tests/context/scoped-recovery/contraction/count.py \
  --root "$PWD" --output /tmp/vive-recovery-contraction.json
```

This is a source-token proxy, not model usage, complete task cost, improved
runtime or a minimum-2× result. Teaching, tool schemas, retrieval, refusals and
repairs remain unmeasured here. A second private candidate saved only four more
tokens by converting a propagated singleton; its extra guard obligations do not
justify making it the next default.
