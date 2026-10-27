# Checked body edits

An agent can replace one scalar function body against an exact source revision. The experimental tool checks the complete updated module before publishing it. A stale revision, malformed body or semantic error leaves the source unchanged.

```sh
python3 surface/tools/edit.py inspect path/to/module.vive --entry solve
python3 surface/tools/edit.py apply path/to/module.vive --entry solve \
  --expect REVISION_FROM_INSPECT --body-file /tmp/body.txt
```

`body.txt` contains one complete brace-delimited body, for example `{ return n + 2; }`. It cannot append another declaration. The entry may be public or private. Existing signatures, other declarations, comments outside the body and file permissions are preserved. A parseable module with a semantic error may be inspected and repaired; an unrelated unresolved error still prevents publication.

## What a successful edit means

`validation: surface-check-passed` means the complete resulting module passed the current Surface checker. `core_admission: not-run` is explicit: the editor does not emit Core, build a native binary or establish that the program meets the user's intent. Run independent behavior tests before accepting the change.

The revision is Git's normal blob identity for the exact file bytes. Computing it neither creates a commit nor adds an object to Git. It binds the source snapshot only. It does not bind a compiler version, imported interfaces, other files or a typed-hole context. Scalar-0 has no module linking. A larger transaction system must version that full context before adding those capabilities.

`inspect` returns the selected body and check status. It does not pretend to provide all usable operations, inferred effects or resource duties. Retrieve source and relevant API contracts separately. No resource, concurrency or synthesis feature is introduced by this tool.

Bodyless Core binding declarations have no editable body. Both inspection and
replacement reject them with `E_ENTRY`; they cannot accidentally select a later
function's body.

## Selected function context

The separate read-only context query checks the complete module, then returns an
exact selected body, its resolved parameter/result contracts, direct callee
signatures, caller names and the nominal types needed to understand those facts.
It includes types used inside nested arms and conversions, not only the public
signature. Unlike `api --entry`, it can select private helpers.

```sh
python3 surface/tools/context.py surface/tests/parameters/program.vive --entry join
python3 surface/tools/context.py surface/tests/parameters/program.vive \
  --entry combine --expand join
python3 surface/tools/context.py surface/tests/parameters/program.vive \
  --entry combine --dependencies
python3 surface/tools/context.py surface/tests/resources/loops/program.vive \
  --entry scan --expand ready --core-library surface/tests/resources/loops/provider.vive \
  --lake /path/to/pinned/lake
```

`--expand` adds a named Surface body and its direct dependencies; repeat it to
include another. Every omitted callee body is marked explicitly. Other omitted
functions are counted, and direct callers of the selected entry are named. Read
the complete source when choosing a new operation or assessing a broader change.
This is bounded retrieval, not semantic slicing or an effect summary: a callee's
signature alone cannot tell an agent what that callee does.

Use `--dependencies` when the task requires called helper behavior. It includes
all reachable Surface callee bodies in the first response, without duplicating a
shared callee. Core binding bodies remain external. This follows the checked call
graph; it is not a proof that the response includes every fact needed for an edit.
In particular, caller bodies, tests, user intent and provider behavior may still
need separate retrieval. This option avoids the repeated response cost observed
in [the twelve-task diagnostic](authoring/context-cost.md).

For opaque resources, the query includes declared access modes and configured
trap finalizers, even when the selected body has no explicit call to that
finalizer. It does **not** infer a flow-sensitive custody/terminal-duty map, prove
external completion or grant foreign execution permission. Core binding bodies
remain in their library. Supply the library to validate a resource module; an
invalid module produces no successful partial context. Use ordinary `inspect`
for a parseable scalar module that needs semantic repair.

The query writes no source and runs no Core/native program. Its source revision
has the same limited meaning as the editor's: compiler and imported-library
changes are not bound by it. The current editor cannot apply resource edits that
need a Core library; that remains a separate extension. Neither paired language
spec needs a semantic change for this read-only tool.

Structured context has overhead and can be larger than a short source file.
Measure requests and expansions as well as the initial reply before claiming
agent-token savings. Whole-agent and Surface/Core acceptance remain unmeasured.

## Concurrent work and interruption

Cooperating editor processes in the same checkout serialize through one ignored local advisory lock. They recheck the source revision while holding the lock; two different edits against one revision cannot both succeed. After validation, the writer synchronizes a temporary file, rechecks the source, atomically replaces it and synchronizes the containing directory.

Ordinary editors do not obey this lock. An external write detected before replacement rejects; there remains a race between the final check and replacement by an uncooperative writer. This is not universal compare-and-swap or a distributed transaction. Different checkouts have separate locks. Coordinate file ownership normally.

Before replacement, a crash preserves the original file. After replacement, the new file may already be visible even if the process exits before replying: inspect again instead of assuming failure. A directory synchronization failure returns `status: applied` with `durability: unconfirmed`, because the visible edit already happened. An abrupt exit can leave an unused `.NAME.edit-*` temporary beside the source; review and remove only that abandoned temporary. The tool refuses source symlinks and files with multiple hard links.

The implementation currently requires POSIX `flock` and directory synchronization, Git and Python. It is tested on this Linux host; Windows support is not claimed. The 64 KiB source budget and all scalar compiler limits remain in force.

## Independent checks

The [file-level tests](tests/test_edits.py) cover stale snapshots, declaration injection, invalid syntax/types, a semantic repair, unrelated errors, Unicode comments, permissions, competing processes, an outside edit during validation, failed replacement, exit before publication and directory-sync failure.

The [native replay](../docs/spec/results/surface-edits.json) edits a private increment helper from `n + 1` to `n + 2`, while retaining a public function that calls it twice. Its independent expectation changes from `n + 2` to `n + 4`, with the appropriate intermediate/domain failures. Both inline and shared emission pass 64 before/after strategy cases through actual Core reference execution and native `-O0`/`-O2`; rejected stale retries preserve the edited source and outputs. The caller's result remains untouched on failure.

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py' -v
python3 surface/tests/edit_integration.py --cc clang \
  --artifacts /tmp/vive-edit-replay --report /tmp/vive-edit-replay.json
```

Use a fresh artifact directory. Missing Core/native tools fail the replay, rather than counting as successful skipped stages.

## Token-cost result

The [format replay](../docs/spec/results/surface-edit-cost.json) uses all six existing source-pilot tasks. One request selects a function by name; the control matches its complete old body. Both run the same source-revision checks, module validation and atomic writer, producing identical file bytes. The text control is a complete-body matcher, not a general patch tool. Its transport-neutral JSON exists in the research harness; the public experimental entry remains the CLI above.

Including serialized complete-source context, revisions, requests and actual replies, the median named/text token ratio is **0.934** with both measured tokenizers: about **6.6% fewer tokens**. This small result does not justify a new source syntax or a claim of 2x efficiency. Tool schemas, provider framing, reasoning, retries and retrieval commands are excluded; there was no agent authoring study. Both sides edit Surface, so this is also not the required Surface/Core comparison.

```sh
.venv/bin/python surface/authoring/edit_cost.py --report /tmp/vive-edit-cost.json
```

The useful demonstrated property is checked publication under a source revision. Full typed decision contexts, multi-file transactions and whole-agent economics remain Experiment A follow-ups in [the research plan](EXPERIMENTS.md).
