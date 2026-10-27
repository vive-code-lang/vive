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
synchronous owner: direct acquisition matching, edit/take calls, explicit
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

Private outcome parameters were frozen at `3d04356`; `738ffa6` preserves the
existing unannotated-parameter diagnostic. Implementation `05ed358` and retained
evidence `d9c2f42` provide:

- 176 frozen cases: 352 reference/1,056 native observations per Clang/GCC,
  both call strategies, O0/O2/sanitizers, nine refusals and two admitted mutations.
- The unchanged thirteen-case owner oracle through ordinary policy helpers:
  26 reference/78 native observations per compiler, including one cleanup when
  an outcome-accepting helper traps while its caller owns the resource.
- Later mixed-width, duplicate-argument and helper-local propagation cases:
  24 reference/72 native observations and six standalone System clients per compiler.
- 106 unit groups; 50 earlier word-library/singleton/propagation/owner emissions
  and source maps unchanged from `03a453b`.

Read [the parameter guide](tests/parameters/README.md) and
[recorded evidence](../docs/spec/results/surface-parameters.json). Historical
reports keep their actual execution bases; they are not relabeled after a merge.
The compiler, C renderer/toolchain and foreign adapters retain their trust limits.

Core `47aeb673`, including D20/C19 and the held-cursor protocol example, is merged
at `f3ca1a5`. Both Core tools were rebuilt, and the full Clang parameter/owner suites plus
GCC later holdouts passed. Paired update `385bc55` adds S-OUTCOME-005;
static checks and 16 Chromium reader cases pass. Published at `9b32882` with verified board receipt; paired files are released. Preserve
the reviewed `1270a564`/152-path inventory and 57 Core fixture rows. Hand back the
paired files after publication so Jeff's next inventory update can proceed.

Private run/review logs are under `.local/surface-scope/`. An optional read-only
Opus owner review was launched earlier; process actual findings if it completes,
but it is not an implementation dependency. Broader next work is the measured
policy-composition cost and an independently frozen transition/retained-obligation
contract, informed by Core's closed-but-held cursor. Do not equate close with release.

## Verification entrypoints

```sh
python3 -m unittest discover -s surface/tests -p 'test_*.py'
python3 surface/tests/parameters/replay.py --lake /path/to/pinned/lake --cc clang \
  --artifacts /tmp/vive-parameters --report /tmp/vive-parameters.json
.venv/bin/python scripts/specs.py --check
```

The [test plan](TESTING.md) and individual corpus guides contain the complete
commands for each profile. Missing required tools fail a gate; skipped native
stages are never passes. Do not rerun unrelated expensive database baselines for
this frontend slice. Rebuild generated spec HTML from Markdown, check the reader
in a browser, and avoid rebuilding the atlas during browser checks.

Cold policy-helper measurement: 368 tokens versus direct 329 (11.9% more), recorded at `0fde782`. Continue the independent held-cursor transition contract under `surface/tests/transitions/`; no transition source lowering is claimed.

Held-cursor boundary replay now passes both compilers: six query contracts, five source refusals, 18 reference/54 native cases and five mutation controls. See `docs/spec/results/surface-held-cursor-boundary.json`. This is generated begin/abort only; full cursor transitions remain pending. Next harden parameter evidence joins (coordinate the active shared checker), then freeze single-owner transfer cases before implementing resource-valued outcomes.

Current next slice: `tests/transitions/outcomes/` freezes private immediately matched owner results, 20 observations and eight refusals. Its ordinary Core wrapper admits 15 procedures; Surface support remains unimplemented. Bind the returned HeldCursor before a scalar guard or user code; terminal cleanup must release then abort on both outcomes. Core owners reviewed this boundary; no Core change is needed. Preserve public/copyable restrictions and distinguish this first same-holder-output case from future retained-input/different-output cases.

Owner-outcome implementation is active in the working tree after `72789ec`: both generated Core strategies admit; Clang passes 40 reference/120 native observations, eight source refusals and four foreign-authority refusals. 115 units pass. GCC and later arm/payload-order checks remain to qualify before publishing. Private reports: `.local/surface-scope/owner-outcomes-*`. Paired files are with the Core D21 writer; coordinate its handoff.
