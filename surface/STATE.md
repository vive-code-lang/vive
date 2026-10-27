# Resume Surface development

`surface/PROGRESS.json` is the authoritative durable status. This short file gives the recovery procedure; successful commands and evidence are recorded there after each logical checkpoint.

1. Read the root/Surface agent instructions and private local collaboration context. Inspect `git status`, the current branch and recent commits before touching files. Everyone works on `main`; preserve unfinished work and incoming commits.
2. Read `surface/PROGRESS.json`, especially `active_work` and `next_checkpoint`. A crash does not turn an in-progress step into a pass.
3. Review `surface/TESTING.md`, the relevant Surface/Core VC contracts, and any retained test failure before resuming implementation. The initial compiler is a bounded development profile, not all of S0.
4. Re-run the checkpoint's listed checks after edits. Keep native tools, reports and build products in ignored locations. Never claim generated Surface integration from handwritten Core fixtures.
5. Update the checkpoint with implemented scope, verification commands/results and exact remaining work, commit a verified logical step, fetch/reconcile and push. Record any unavailable collaboration notification privately.

Current checkpoint: scalar-0 is implemented and has independent Core/reference/native integration evidence. A Python standard-library frontend is the development implementation choice; this does not settle the production compiler language or add a Python runtime dependency to generated programs. The root numeric prototype remains separate. Broader S1/S2 work and the agent study remain open.

Published inference checkpoint `55facdc` adds monomorphic private-parameter inference, selective API retrieval and the fixed six-task source probe. Sharing checkpoint `c7d3bd5` adds optional shared scalar procedures with independent native checks and mixed size evidence. The checked-body editor adds stale/invalid/concurrent publication controls and a separate native before/after replay; it remains experimental. Its source ratio is below the minimum efficiency floor; retain that negative result. Use `PROGRESS.json` to distinguish verified inference/sharing work from the next revision-checked edit or resource experiment. A published checkpoint is a recovery point, not an instruction to stop autonomous development.

Scalar Result constructors and direct `return helper(args);` forwarding have independent inline/shared Core/reference/native evidence, published in `c0846cf`. Forwarding requires identical nominal payload contracts. Exhaustive direct-call matching now has independent callable and standalone evidence in `docs/spec/results/surface-matching.json`; copyable Result locals now have their own evidence; structured payloads and propagation remain pending. Read `tests/results/README.md` and `docs/spec/results/surface-forwarding.json`. The eight combined operation/cleanup cases frozen in `tests/resources/cleanup-policy.json` now have a hand-authored Core/native control: preserve both errors, including zero, and finalize exactly once in the modeled client. This is prerequisite evidence, not generated Surface cleanup. The later Result-local checkpoint below supplies composition; structured cleanup-error cases and the explicit resource cleanup connector remain next, without weakening custody or error preservation.

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py' -v
python3 surface/tests/integration.py --report /tmp/vive-surface-tests.json
.venv/bin/python scripts/specs.py --check
```

The integration command requires Core's pinned Lake on `PATH`, or `--lake /path/to/pinned/lake`, plus a system C compiler. The runner builds Core tools and atomically records `running`, `failed` or `passed` progress; a crashed `running` report is incomplete and must be rerun. The committed successful report is `docs/spec/results/surface-scalar.json`. Update it only after running the actual gate against the current compiler/oracle inputs.

Start by inspecting `git status --short`, `surface/PROGRESS.json`, `surface/TESTING.md` and any files already present under `surface/compiler/` or `surface/tests/`. Follow the exact resume commands recorded in `active_work`; do not discard partially implemented files or assume an absent report means success.

Active continuation: copyable scalar-payload Result locals are implemented and independently verified. Read `docs/spec/results/surface-locals.json`: each compiler passed 225 callable inputs under both call strategies (450 reference/1,350 native), 16 standalone cases, mutation/edit controls and nine separate postimplementation holdouts. Prior constructor/forwarding/matching and 391 scalar cases were replayed. Paired specs are draft.13/contract12. Next freeze structured arity-0..2 outcomes that preserve both operation/cleanup errors, then implement the bounded slice before generated cleanup. Opus 5.5 max design review supports small staged composition; its advice does not change existing syntax or add a must-use/immutability rule. A checkpoint is a recovery point; continue autonomously.

Next active slice: `tests/structured/` freezes 624 pure named-outcome cases before compiler support. Zero to two scalar payloads, nullary alternatives, independent local copies and exact-arity exhaustive matches are the bounded scope. No records, nesting or resource copying. Read its README and PROGRESS active_work. Jeff/Vive Sync f89 owns the combined paired-spec landing until handoff; do not overlap those files. The earlier Result-local implementation/evidence is published in 4b213f5/e16f21b via1181677.

Structured outcomes: implementation8afd2be is locally committed; 624 frozen cases pass both compiler/strategy/reference/native matrices, with six additional holdouts, two standalone clients, mutation controls and earlier Result regressions. See `docs/spec/results/surface-structured.json`. Code consultation and coordinated paired-reference publication remain pending. Jeff has published combined draft.13 at3c9d843 (review pin942f474); fetch/merge it before composing the next focused spec input. He owns the next combined draft.14 manifest/render as well.
