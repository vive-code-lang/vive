# Readonly Words libraries that share helpers

Ordinary Source-defined readonly word-window libraries now compose through a
rooted acyclic module graph, including shared dependencies and domain-only leaves.
The existing 32-module/depth-16 budgets, canonical domains, private visibility,
single incoming readonly root and descriptor nonescape remain. Each call uses
Core's existing checked relative-window frames; the parent is restored before
later use, including trap cleanup. Provider-bound and forwarding profiles keep
their separate topology. No count/Words loop, mutable/stored view, record,
resource, host or Bytes mixture is added.

The [contract](CONTRACT.md), [fourteen manual histories](CASES.json) and five
Source modules were frozen at `e69ef6263` before admission changes. The actual
old frontend refuses S_VIEW at its two-module limit. An earlier pre-freeze
reserved function name caused S_SYNTAX; renaming it before the freeze changed
no arithmetic answer. Source refusal tests initially used a forwarding form
without parentheses; correcting only that actor reaches the intended S_VIEW.
Both original receipts remain separate.

**42 focused methods pass normally and under optimized Python; 81 units pass.**
They include the new Source/actual Linked checks plus delivered Bytes DAG,
provider-window and Words alias gates. Shared target aliases, complete partitions,
private domains, scalar-only public roots, view-only access, unused mixed
carriers/prototypes/records, cycles and actual module/reconstructed depth budgets
are checked. The structural graph validator is shared; carrier authority remains
separate. Cached approval flags grant no admission.

The first actual runtime exits 0/report passes: **75 successful commands,
28 Reference / 56 native observations** across both normal export modes and
GCC O0/O3. Ordinary check/API/context/body inspection, eight normal exports and
real Core admission pass. Native consumers check unchanged complete backing and
trap-output sentinels. Cases include maximal words, arithmetic overflow, nested
relative windows, invalid/empty ranges, domain traps and parent reuse. All
sixteen owned executables were retired: **252,288 logical / 262,144 allocated
bytes**. No Rust output; active shared Core/tools remain retained.

Producing base `622f88684` plus captured compiler/test files and prebuilt tool
identities is not clean-commit or fresh-Core qualification. Paired D151/C162
reviews the existing Core frames/ABI with no Core source or lock change. Initial
spec generation stopped at the old checkpoint-edition metadata; aligning the
checkpoint restores generation/check without weakening validation.

```sh
python3 surface/tests/libraries/word-spans/module-dag/runtime.py /tmp/vive-word-dag \
  --head "$(git rev-parse HEAD)"
```

Use unused output and stable HEAD/compiler/inputs/tools. Raw packet:
`/tmp/vive-word-dag-runtime-394-1113` plus sibling receipts; Source/spec checks
use `/tmp/vive-word-dag-394-*`. Immutable retention is pending. Public edit
qualification, broader integration, native refinement, performance/deployment
and minimum whole-agent cost gates remain separate. Structural metadata checks
do not authenticate source omitted from invented Python objects.
