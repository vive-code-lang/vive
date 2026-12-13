# Forward calls into a private resource module

A [client](alias.vive) can expose an unchanged procedure with a public
import. To fix an input, write an ordinary function. Here `..` supplies
`value` by name. The other argument chooses the worker’s ordinary flow.

```vive
pub import "../resources/worker.vive" as w (run)

pub fn ordinary(value:w.Value):w.Report => w.run(.., flow: 0)?
```

The client and its [explicit counterpart](explicit.vive) expose five entries.
They use two workers with distinct private owners and nominal result types.
`chained` reaches the first worker through a [bridge](bridge-alias.vive).
Only the [file provider](../../resources/nested/library.vive) needs a native
foreign-module grant. Granting the forwarding client does not authorize the
provider’s foreign calls.

Run the examples from the repository root.

```sh
./vive check surface/tests/modules/resource-forwarders/observe.vive
python3 -m unittest surface.tests.component.test_resource_forwarders
python3 surface/tests/modules/resource-forwarders/replay.py
python3 surface/tests/modules/resource-forwarders/replay.py --migrated
```

The last command [migrates](../../../../docs/migration.md) the draft clients,
bridges, workers and file provider. Both replays select from the original
[42 histories](../../resources/nested/cases.json) plus a [case](corpus.json)
where fixing flow zero or three changes the outcome at the same input.
Each replay checks 304 scripted Reference calls and 912 native calls at O0,
O2 and with address and undefined-behavior sanitizers. The unchanged native
observer uses real files and records events and releases. For a one-input
entry, the C adapter drops only the fixed input. The default replay also
changes the bound flow and the owner read, then checks the changed outcomes
in Reference and native C.

## Historical qualification

The following results and commands belong to the draft source at `e7eda420`.

The contract frozen at `96e6bbd1` is implemented and qualified at `e7eda420`, using
coherently built Core tools from `b424ee44`. Both Clang and GCC pass **608 Reference
and 1,824 native observations**, including O0/O2/ASan+UBSan and both call strategies.
The [complete evidence](../../../../docs/spec/results/surface-resource-forwarding.json)
retains the original physical-owner expectations, refused programs and mutations.

```vive
module client;
import worker;
pub run = worker.run();
pub ordinary = worker.run(flow:0);
```

The target must already export a closed public value contract. Its resource
implementation stays private, and an explicit checked Core library remains
required. The short declaration elaborates into an ordinary call: no closure,
owner transfer, provider authority or new cleanup rule is introduced. Calls
through aliases still contribute to acquisition analysis. Public owners,
multiple providers and imported owner transitions remain outside this profile.

Read the [frozen protocol](PROTOCOL.md). Both roots and their bridges materialize
beside unchanged `worker.vive`/`mirror.vive` dependencies from the resource-module
corpus. The original 42 physical-owner expectations remain untouched; one literal
holdout distinguishes bound flow zero from flow three at value five.

```sh
.venv/bin/python surface/tests/modules/resource-forwarders/replay.py \
  --lake PATH_TO_CORE_LAKE --cc clang \
  --core-tools-built-from ACTUAL_CORE_BUILD_REVISION \
  --artifacts .local/resource-forwarding-clang \
  --report .local/resource-forwarding-clang.json
```

Use a fresh artifact directory and a clean committed checkout. Repeat with GCC;
the runner includes O0/O2/sanitizers, missing/wrong host grants and admitted wrong
literal/physical-owner controls. Bound exports use a small C arity adapter; it
does not inspect provider controls or expected outputs. Keep source wrapper
savings distinct from complete project/provider and whole-agent costs.

Seven located source refusals, an absent provider and 40 missing/wrong host grants
pass per compiler. Four admitted mutations change a bound flow or the physical
owner being read; the independent oracles detect each. All **1,216 sanitizer
execution logs** are empty across both compilers. Public CLI APIs equal the
explicit controls, including distinct nominal reports. All ten alias/explicit
export pairs emit byte-identical Core and C under each compiler run; this is
finite artifact equality, not a new deployment-size or performance benchmark.

The first attempt is retained as failed: concurrent query refreshes collided
while writing Lean dependencies, and the other run reached an inconsistent
Reference build. A coherent Core execution/query build and a cooperating-process
Surface query lock preceded the successful attempt. Disabling that lock fails
the concurrency witness. Direct Lake builds still need checkout coordination.
Raw logs and emitted files remain local; record validation without those files
checks the retained observations, not independent custody of the process logs.
