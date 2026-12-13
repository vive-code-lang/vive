# Who owns the cursor after a refusal?

The [client](program.vive) imports the checked
[cursor protocol](../../../../core/design/protocol-obligations/regolith/cursor.vive).
Each call has its own rule for returning an owner.

| Operation | Success | Refusal |
| --- | --- | --- |
| Open a transaction's cursor | New live cursor | Original transaction |
| Close a live cursor | New held cursor | New held cursor and a cause |
| Release a held cursor | Transaction | Transaction |
| Abort a transaction | Nothing live | Nothing live |

A refused close can have cause 0. The client keeps the refusal separate
from its cause. A check before the close must settle the live cursor.
Once either close exit returns, a failed cause check must settle the
held cursor. Even if release fails, the client must still abort the
returned transaction.

The `retain` entry also checks an argument while the original
transaction is live after a refused open. The `checked` entry narrows
the provider's returned reason before continuing. Both routes abort the
transaction if the check refuses.

## Check the exits

Run from the repository root after building the tools.

```sh
./vive check surface/tests/transitions/outcomes/program.vive
python3 -m unittest surface.tests.component.test_transition_bindings
CC=gcc python3 -m surface.tests.transitions.outcomes.replay
```

The replay covers twenty [base rows](cases.json), those twenty plus
[four retained transactions](../retained/cases.json), and six
[reason checks](../retained/guard-cases.json). Reference substitutes
scripted replies for the foreign operations. C uses the independent
[observer](observer.c) at O0, O2 and with address and undefined-behavior
sanitizers. It checks the order of operations, transaction identity,
status, output words, untouched sentinels and that no phase remains live.
The actor models the foreign operations. These finite runs do not
exercise a storage engine.

The [earlier guide](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/transitions/outcomes/README.md)
records the draft binding rules and implementation experiments.
