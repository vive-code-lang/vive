# Resource edits with real files

Clean `99db18f3` source passes **72 Core Reference observations and 216 native
calls**, using Core tools rebuilt at `2247987d`. All **144 successful opens and
144 closes** preserve file contents and leave no live file. Native execution
uses Clang O0/O2 and fatal ASan/UBSan. [Exact receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/physical-files.json)
retain commands, inputs, outcomes, provider events and stale-edit refusals.

Jeff / Mogball supplied the original helper, scripted provider, physical tmpfile
adapter, observers and twelve literal histories independently of this editor.
They were preserved unchanged at `dd3f5969`. The [frozen contract](CONTRACT.md)
adds two specific edits: change one helper error payload from 0 to 3, then
rewrite the caller with explicit `keep` acquisition and failure propagation.
Only the intended helper case changes; acquisition refusal remains `Err(0)`.
Malformed finalization and modeled traps retain the 111/222 output sentinels.

Each provider is freshly captured by the internal resource editor. Every
accepted edit is subsequently emitted through the **normal** Surface CLI and
checked by Core; no temporary-word, terminal-drop or lazy-local mode is used.
Four stale retries refuse without changing the accepted files. Both inline and
shared calls pass before and after both edits.

```sh
.venv/bin/python surface/tests/editing/physical-files/check.py \
  --lake /path/to/pinned/lake --core-tools-built-from REVISION \
  --artifacts /tmp/vive-file-edits
```

Use a new artifact directory. The receiver labels dirty source and fails missing
or skipped execution stages. Reference traces observe a scripted pure provider;
they do not open files. Physical effects come from separately authorized C
leaves, which remain trusted. These finite Linux cases do not establish general
native refinement, asynchronous cancellation safety, concurrency, OS close-error
handling, agent success or token savings. The ordinary editor remains unchanged;
this qualifies an [internal provider-bound experiment](../provider-snapshot/README.md).
