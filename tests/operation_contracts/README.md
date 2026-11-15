# Independent operation-contract fixtures

Run the commands below from the repository root to exercise the frozen fixture
and its independent transition model. The report is disposable output.

Read the [cross-layer profile](../../docs/research/operation-contracts.md).
`histories.json` freezes literal observations before a new transition model or
Surface adapter. It does not reuse generated Core or native results as its oracle.
The existing Core owned-read fixture remains a separate prerequisite with its
own source, generation range and evidence.

Shape references factor repeated expectations. Every history fixes its initial
generation, event arguments, accepted/rejected decision, complete custody/access
shape, contents and result count. A shutdown prefix ends unresolved; only an
explicitly separate drain trace advances it. No backend execution is claimed.

Freeze `b18e297d` precedes model `5309173c`. The [model report](../../docs/research/results/operation-contracts-model.json)
records 13 histories, 93 checkpoints and ten concrete policy counterexamples
from clean source at that model revision. Positive target completion, caller
reuse and authorized transfer all occur; the shutdown prefix remains unresolved.

```sh
python3 -m unittest discover -s tests -p 'test_operation_contracts.py' -v
python3 tests/operation_contracts/check.py --report /tmp/vive-operation-model.json
```

The model imports neither compiler nor fixture shapes. Its checked observations
are compared against the earlier literal corpus. Its assumptions about receipt
authenticity and terminal quiescence are inputs, not tested native facts.
Next: review the Surface/Core source profile and add real generated-source and
adapter observations. No native or OS result is included here.
