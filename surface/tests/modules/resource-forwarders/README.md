# Compact forwarding into private resource implementations

The candidate at `96e6bbd1` now passes source checking and both emitters. Native
qualification is pending; do not substitute these unit checks for execution.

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
