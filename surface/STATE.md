# Resume Surface development

`surface/PROGRESS.json` is the authoritative durable status. This short file gives the recovery procedure; successful commands and evidence are recorded there after each logical checkpoint.

1. Read the root/Surface agent instructions and private local collaboration context. Inspect `git status`, the current branch and recent commits before touching files. Everyone works on `main`; preserve unfinished work and incoming commits.
2. Read `surface/PROGRESS.json`, especially `active_work` and `next_checkpoint`. A crash does not turn an in-progress step into a pass.
3. Review `surface/TESTING.md`, the relevant Surface/Core VC contracts, and any retained test failure before resuming implementation. The initial compiler is a bounded development profile, not all of S0.
4. Re-run the checkpoint's listed checks after edits. Keep native tools, reports and build products in ignored locations. Never claim generated Surface integration from handwritten Core fixtures.
5. Update the checkpoint with implemented scope, verification commands/results and exact remaining work, commit a verified logical step, fetch/reconcile and push. Record any unavailable collaboration notification privately.

Current checkpoint: scalar-0 is implemented and has independent Core/reference/native integration evidence. A Python standard-library frontend is the development implementation choice; this does not settle the production compiler language or add a Python runtime dependency to generated programs. The root numeric prototype remains separate. Broader S1/S2 work and the agent study remain open.

Published inference checkpoint `55facdc` adds monomorphic private-parameter inference, selective API retrieval and the fixed six-task source probe. Sharing checkpoint `c7d3bd5` adds optional shared scalar procedures with independent native checks and mixed size evidence. The checked-body editor adds stale/invalid/concurrent publication controls and a separate native before/after replay; it remains experimental. Its source ratio is below the minimum efficiency floor; retain that negative result. Use `PROGRESS.json` to distinguish verified inference/sharing work from the next revision-checked edit or resource experiment. A published checkpoint is a recovery point, not an instruction to stop autonomous development.

Scalar Result constructors and direct `return helper(args);` forwarding have independent inline/shared Core/reference/native evidence, published in `c0846cf`. Forwarding requires identical nominal payload contracts. Exhaustive direct-call matching now has independent callable and standalone evidence in `docs/spec/results/surface-matching.json`; copyable Result locals now have their own evidence; structured payloads now have separate evidence; propagation remains pending. Read `tests/results/README.md` and `docs/spec/results/surface-forwarding.json`. The eight combined operation/cleanup cases frozen in `tests/resources/cleanup-policy.json` now have a hand-authored Core/native control: preserve both errors, including zero, and finalize exactly once in the modeled client. This is prerequisite evidence, not generated Surface cleanup. Result locals and named scalar outcomes now supply composition; the explicit resource cleanup connector remains next, without weakening custody or error preservation.

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py' -v
python3 surface/tests/integration.py --report /tmp/vive-surface-tests.json
.venv/bin/python scripts/specs.py --check
```

The integration command requires Core's pinned Lake on `PATH`, or `--lake /path/to/pinned/lake`, plus a system C compiler. The runner builds Core tools and atomically records `running`, `failed` or `passed` progress; a crashed `running` report is incomplete and must be rerun. The committed successful report is `docs/spec/results/surface-scalar.json`. Update it only after running the actual gate against the current compiler/oracle inputs.

Start by inspecting `git status --short`, `surface/PROGRESS.json`, `surface/TESTING.md` and any files already present under `surface/compiler/` or `surface/tests/`. Follow the exact resume commands recorded in `active_work`; do not discard partially implemented files or assume an absent report means success.

Active continuation: structured outcomes and audit corrections are published through `0cab48a`. Read `docs/spec/results/surface-structured.json` for the exact replay bases: each compiler passed the 624-case matrix under both call strategies, nine postimplementation holdouts and two standalone clients. Both name-resolution defects found during review are fixed; 65 unit groups and exact Core emission carry for 122 earlier programs passed. No generated resource cleanup is claimed.

Paired draft.15/contract14 is integrated from Jeff/Vive Sync f89's `cdaed43` handoff. It covers the named-outcome rules and helper-name migration. Both references, the maintained checks and 16 Chromium theme/viewport/reader cases pass. The rebuilt atlas includes the structured-outcome guide; 188 pages and 32,326 local links pass integrity checking. Core review pin remains `65f3d55f`; later Core refactors retain their own replay/review scope. Follow current board claims before the next shared spec edit.

Next active slice: `tests/resources/exit-policy.json` freezes 13 one-owner early-return, ordinary-error and modeled-trap observations. `interface-facts.json` freezes cursor occupancy facts independently of the upcoming query. The opaque hand-authored control now passes 13 reference and 39 native observations per compiler, six custody/privacy rejections, three host/reference rejections and six admitted mutations. See `docs/spec/results/surface-resource-exits.json`; 70 unit groups pass. These are control results, not generated cleanup. The Core team owns the checked declaration query; Surface consumes it through a thin adapter. Cancellation/suspension and actual machine faults are separate future witnesses. Continue autonomously after each recovery checkpoint.

Query-adapter recovery: `tests/interfaces/` freezes public declaration, opacity and returned-loan facts, independent of the Core query schema. The positive client admits nine procedures; the invalid client rejects its abandoned ticket. Query execution/normalization has not run. Await the Core team's callable interface before implementing the thin adapter; do not duplicate their checker or treat these fixture facts as a query implementation.
