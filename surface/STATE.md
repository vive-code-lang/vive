# Resume Surface development

`surface/PROGRESS.json` is the durable checkpoint. A published checkpoint is a
recovery point, not an instruction to stop autonomous development.

## Resume safely

1. Read root/Surface agent instructions and `.local/LOCAL_AGENTS.md`. Catch up on
   the authorized project board before choosing scope. Inspect `git status`, the
   current branch and recent commits; preserve unfinished work and peer commits.
2. Read `active_work` in `PROGRESS.json`. A crashed `running` report is incomplete;
   it does not become a pass. Inspect retained failure logs before retrying.
3. Read the affected tests and Surface/Core VC contracts. Preserve independent
   expectations, all resource profiles including SSH, and explicit unsupported
   cases. Never refresh an oracle merely to accept new implementation behavior.
4. Run the actual affected Surface → Core → reference/native path into a fresh
   ignored artifact directory. Record the tool/source bases. Core and the
   independent Turing-model proof project use different pinned Lean toolchains.
5. Save the checkpoint after material work, commit focused tested changes, fetch
   and reconcile `main`, then push and verify the mandatory board notification.
   Continue the next authorized slice after publication.

## Current implementation

The Python development frontend at `./surface/vive` emits checked Core; generated
programs do not require Python. This does not settle the production compiler
language. Root `./vive` remains the independent numeric control.

Implemented pieces include bounded scalar domains/Bool, local and monomorphic
private scalar inference, checked control flow, direct word exports, optional
shared helpers, selected API retrieval and revision-checked body edits. Scalar
Results and named outcomes support independent locals, matching, forwarding,
exact-error `?`, and now explicit private copyable outcome parameters.

The checked Core library bridge supports scalar words and explicit singleton
reconstruction. The experimental opaque-owner bridge supports one unanchored
synchronous owner: direct acquisition matching, immediate owner transitions, edit/take calls, explicit
ordinary finalization, and selected cleanup on modeled Surface trap edges.
Unique nominal/mode mapping eliminates the old forwarding adapter. Core/native
faults, cancellation, general loans, nested obligations and resource-valued
outcome parameters remain outside this profile.

Public outcome inputs, general generics, signed/wide domains, host views,
traversal and broad concurrency/resource integration remain open. S1 and S2 are
not complete. The six-task source probe misses the minimum 2x target; whole-agent
cost remains unmeasured. Direct owner source costs 329 tokens versus the prior
460 including its adapter, with only the recorded finite-case comparability.

## Latest work and evidence

Private copyable outcome parameters are published at `9b32882`: the 176-case
oracle, later width/alias/propagation holdouts and the original thirteen-case
owner integration retain separate source/tool provenance in
[the parameter evidence](../docs/spec/results/surface-parameters.json).
Cold policy composition costs 368 tokens versus direct 329 (11.9% more), recorded
at `0fde782`; do not call helper extraction a single-task token win.

The held-cursor boundary control at `41a9cde` checks six query contracts and
actual Surface begin/abort execution only. Its historical transition exclusions
remain accurate for that control. The newer **S-OWNER-002** slice is separate:

- `72789ec` freezes twenty owner-transition cases and eight source refusals.
- `82158d6` implements private immediate matching with one consumed input and
  the same returned opaque owner slot on both ordinary exits.
- Original Clang/GCC runs each pass 40 reference/120 native observations,
  eight source refusals, four foreign-grant refusals and a cause-discard control.
- Later reversed-arm and scalar-first variants each pass 14 reference/42 native
  observations with Clang. They are postimplementation source holdouts.
- `6e6ddde` retains those original results with tools built at `f3ca1a5`.
  `83020d9` joins records to literal cases, strategies, profiles and cleanup traces.
  118 unit groups pass; fifty older emissions and source maps remain unchanged.

Read [the transition guide](tests/transitions/outcomes/README.md) and
[its evidence](../docs/spec/results/surface-owner-outcomes.json). The returned
holder's terminal handler must be active before payload guards. Both ordinary
close outcomes, including error zero, retain that holder. The fixture releases
it and then aborts the returned transaction once on either release outcome.
Ordinary error combination remains explicit source. There is no copied/stored
owning result, retained-input refusal, differing returned slot, loan or
cancellation connector in this slice.

Core through `b5b940a` is merged at `4290d59`. Both Core executables were rebuilt
there; both complete Clang/GCC transition suites pass again. The new replay is
retained separately without relabeling the original results. The shared spec files are handed to this Surface update: retain
D21/C20, reviewed `0d595090`/161-path inventory and all 58 Core fixture rows.
Both paired specs, 16 Chromium reader scenarios and 198 atlas pages/34,066
local links pass. Published at `b0511e8` with verified board receipt; paired files
are released to Jeff for his StoredWord review. Do not leave the next task waiting for a user
prompt after publication.

The optional read-only Opus implementation consultation ended at its output
limit without review findings. It is not a pending dependency or an approval.
Private review/run logs remain under `.local/surface-scope/` and are never published.

## Next implementation direction

Keep the explicit transition client as the semantic control. Measure complete
source, including wrapper and terminal-policy bodies, before claiming token
compression. Freeze independent cases for retained-input refusal or different
returned owners before extending admission; coordinate the Core metadata
boundary. Async pending-close work is a separate research input and does not
justify inferred retries or cancellation cleanup. Preserve SSH and all other
resource profiles, and continue toward the unachieved minimum 2x gate.

## Verification entrypoints

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py'
python3 surface/tests/transitions/outcomes/replay.py --lake /path/to/pinned/lake \
  --cc clang --artifacts /tmp/vive-owner-transitions --report /tmp/vive-owner-transitions.json
.venv/bin/python scripts/specs.py --check
```

The [test plan](TESTING.md) and corpus guides contain each profile's commands.
Missing required tools fail a gate; skipped native stages are never passes.
Do not rerun unrelated expensive database baselines for this frontend slice.
Rebuild spec HTML from Markdown; check the reader in a real browser and avoid
rebuilding the atlas during browser checks.


## Retained-input follow-up and next work

`163cf63` freezes the direct-open/refusal source, the unchanged prior twenty-case
oracle, four new retained-transaction cases and seven source refusals.
Implementation `5fa23cf` passes Clang/GCC: 48 reference/144 native observations
per compiler, seven source refusals, four grant refusals and a cause-discard
control. Both full suites pass again after Core through `e03806b` was merged and
rebuilt at `0d97415`. Original reports retain their earlier tool/source bases.

Later discarded-scalar guard checks at `c334446` pass another 12 reference/36
native observations per compiler. An initial unsupported absolute import in that
harness was corrected to a relative path without changing expectations. The
selected retained owner is protected before guarding even an unused payload.
121 unit groups pass; older fifty emissions/maps and both same-output-owner
transition emissions remain unchanged. Both paired specs, sixteen Chromium
reader cases and 199 atlas pages/34,244 links pass. Preserve D21/C20, reviewed
`b899412c`, all167 reviewed paths and59 fixture rows.

Complete source is 912/917 tokens versus 896/898 under cl100k/o200k, including
remaining wrapper bodies. No compression or whole-agent acceptance claim follows.
Evidence is in `docs/spec/results/surface-retained-owner.json`; source accounting
is in `surface-retained-source.json`. Publish the focused checkpoint, reconcile
incoming independent libraries/ports without relabeling execution provenance,
notify the board and return paired-file ownership.

Continue the scoped ordinary-finalization experiment in `PLAN.md`: preserve the
explicit owner clients and library-specific error policy, freeze early-return,
refusal, cleanup, trap and combiner-failure behavior, then compare complete source
candidates before extending the parser. Do not invent a universal cleanup-error
wrapper or equate a new keyword with token efficiency. The current 2x gate remains
unmet, and cancellation/loans/ownerless success remain separate work.


## Active private-owner helper work

Retained-input work is published through `3ac4afd` with a verified board receipt.
The scoped-syntax screen at `361a960` parks both unimplemented spellings: 364/371
tokens exceed the 329-token explicit control. It adds no keyword or parser rule.

`66c4d35` freezes a private `edit` owner helper and nested relay against the
original thirteen-case oracle. `1cc0ba9` preserves the existing S_RESULT diagnostic
for an attempted non-outcome return. Those source-only commits are published.
Implementation is currently uncommitted in frontend.py, ownership.py and shared.py;
its original Clang/GCC replays pass 26 reference/78 native cases each with all
new and prior refusals. 121 existing unit groups pass. Later mixed outcome/owner
parameter and helper-local `?` controls are running under `.local/surface-scope/owner-helper-later-*`.

Shared helpers retain the typed owner on both success and private trap exits;
only their caller selects finalization. Inline calls alias the same owner slot
without copying it. Private take bodies, public owner inputs, owner returns,
multiple owners and loans remain unsupported. Process the later reports, preserve
old emission comparisons, commit focused implementation/evidence, then coordinate
paired status files currently held by Jeff for his projected-field/occupancy update.


Private helper implementation is now committed at `fd5b956`, with evidence at
`5bc9db6`. Original and later mixed-parameter/propagation sources each pass
26 reference/78 native cases per Clang/GCC. Lost-owner admission and swallowed-trap
mutation controls pass separately. Core and its director reviewed the rule;
query/live-slot signatures alone do not establish physical identity, so retain
the source ban on consumption/replacement and the independent native observer.
Jeff released Core `5e278b4` and paired D22/C21. Merge it, rebuild/replay locally,
preserve its source inventory and add the bounded helper status before publishing.
This supersedes the earlier uncommitted/running note above.
