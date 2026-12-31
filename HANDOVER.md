# Vive recovery checkpoint

Refreshed 2026-12-31 UTC. Use sections 2-7 to pick up work. The dated logs
after section 12 preserve evidence and decisions, not a second work queue.

## 1. Project and workstream

Vive is a research-stage language with a checked Core and a Surface frontend.
The acceptance workload is feature-equivalent DefraDB, with measured deployment
size and performance. The maintained work is bounded language integration,
qualification and application controls. Production compilation and database
parity remain future milestones.

## 2. Goal and governing instructions

The draft 523 preview is published. Keep v1 open. The owner requested
a full review against Blood, clean pre-1.0 changes rather than preserving
accidental behavior, and small, frequent, tested pushes. Keep the compiler
preview, the permanent language lock and database acceptance separate.
The earlier experiment instructions below remain relevant to their own work.

The user asked for thorough research into published proofs and techniques,
and to expand the plan for both Surface and Core. After the shared signed
frame and its handoff, the user requested: "go ahead and implement both
experiments and verify them". These are the checked Core motion classifier
and the Surface single-edge diagnostic snapshot comparison. Neither changes
the language contract or asks for a new grammar or optimizer default.
The follow-up requested a verified run "with the compiled Surface driver";
the startup-inclusive edit and repair are complete, not queued.
The subsequent instruction was to continue until all experiments were complete.
The eligible paper follow-ups and receiver checks below have run. Do not
reinterpret an open interface, acceptance decision or missing historical
archive as permission to manufacture evidence or replay a frozen model cohort.
The next instruction was to coordinate the remaining decisions with the
other agents and keep committing along the way. Publish each verified
workstream independently; a delivered request is not an owner decision.

Work autonomously, preserve the already recovered Pi-Sol history, publish
qualified changes separately on `main`, and retire task-owned scratch. The
Shahzad lead owns integration, tool builds and publication; optional delegates
draft or review in isolation. No shared Git hold applies.

## 3. Constraints

- Fetch canonical `main` and use a separate worktree. Preserve the original
  checkout and its historical tool cache; do not change either existing
  checkout listed below. Check `git status` and upstream ancestry before
  writing. Use small Conventional Commits on `main`, never a force push.
- Keep the next Core experiment fixture-only. Contact Core owners before
  changing shared paths, admission, optimizer policy, runtime or ABI.
  Preserve independent expectations, historical failures, provider pins
  and the SSH example. Read both specifications and the
  [paired workflow](docs/spec/README.md) before a language change.
- Treat the entire tree, including ignored paths, as publishable. Keep
  credentials, transport settings, and private history outside it; read the
  optional machine-local pointer without copying private state. Use ASCII
  punctuation and follow [AGENTS.md](AGENTS.md).
- No disk-backed compiler rebuild on this WSL host at the measured headroom.
  Check `df -h / /mnt/c`; reserve 20 GiB on both backing volumes after
  estimated growth. Use source-matched tools, a bounded RAM-only replay with
  a measured memory budget and no disk-backed build output, or another host.
  Track and retire exact owned scratch per the [artifact rules](docs/artifacts/README.md).

## 4. Current state and provenance

| Workstream | Current state | Provenance and boundary |
| --- | --- | --- |
| Preview | [preview-523-r7](https://github.com/vive-code-lang/vive/releases/tag/preview-523-r7) at `f858076eb01be2b3dc3113a4b4a8ff441fb2aff3`, draft 523 / contract 535; reviewed source `11e9a6f718`. | **PUBLISHED** as a prerelease. [Tag, four digests and offline install verified](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8243521323). Keep both earlier drafts unpublished. No stable lock. |
| Agent controls | [Public comparisons](surface/authoring/README.md#compare-public-controls) on the preview's installed Linux x86-64 wheel. | [Verified](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8242666415): 108 draft cases, migration, guides, stale refusal, 26 final observations per Blood/Vive arm, 12 scripted authoring treatments and 28 replays. No held-out result. |
| Compiler revisions | Historical classifier/snapshot fixtures used `85384239a3`; the new editor comparison used `65aee0f91c`. The scalar cohort used the Linux wheel from `5381906282`. | **VERIFIED**: binary digests and run scopes are linked below. Fetch current `origin/main` at pickup. |
| Local checkouts | Release repairs use the dedicated `vive-repair28` worktree. The original `vive` at `c2e0c89101` and `vive-count-four` at `725f6afbb8` are historical controls. | Preserve other worktrees and unowned changes. Verify the intended branch and upstream before landing. |
| Shared signed Core frame | Published for successful scalar shared `compare_value`. Checks actual Reference return, all physical caller slots and unchanged memory. Shared branch has only a local theorem. | **VERIFIED** publication and source. **CLAIMED** from the [producing receipt](docs/research/math-corpus-coverage/experiments.md#prove-the-generated-shared-signed-reference-frame), not rerun: exit 0, 177 Surface, 295 Reference and 590 native observations. No native theorem. |
| Core loop motion | `ec4cb5ee22` distinguishes eight anticipation/permission controls and does not move any fallible operation. | **VERIFIED**: focused runner exit 0, including guarded and peeled workers, 13 Reference, 52 untouched native and 13 instrumented histories, plus four Reference and eight native division decisions. [Receipt](docs/research/math-corpus-coverage/experiments.md#distinguish-anticipation-from-permission). |
| Surface diagnostics | `70c9b228d8` reuses one parse per observation; all eligible admissions still run. | **VERIFIED**: original regression and scaled comparison both exited 0. Across 12 timed pairs on a 24-function module the complete reports matched, including the blocked caller. [Timing boundary and samples](docs/research/math-corpus-coverage/experiments.md#reuse-a-parsed-module-without-reusing-diagnostics). The separate arithmetic-guidance cohort was not rerun. |
| Compiled Surface edit | `5a2aaa63c3` compares fresh native processes on the named-export example at compiler source `d468b69e3b`. | **VERIFIED**: [48 observed reports and four stale refusals](benchmarks/results/2026-12-11-surface-compiled-edit/README.md); unchanged reports and repaired execution. Neither state met the performance threshold. |
| Persistent LSP | The publication-only patch sent one report instead of nine. No latency adoption. | **VERIFIED**: [192 timed updates and matched controls](benchmarks/results/2026-12-12-editor-publication/README.md). |
| Scalar repair | The length-matched control and arithmetic example each solved the same five of eight tasks. | **VERIFIED**: [22 graded and metered attempts](docs/research/math-corpus-coverage/experiments.md#compare-equal-length-executed-examples-on-new-tasks); not the #76 cohort. |
| Mutable traversal | The private bridge's exact-index control detected the wrong visitor argument even when all final bytes matched. | **VERIFIED** saved receipt: [14 Reference observations and 49,180 visits](surface/tests/libraries/scoped-traversal-bridge/README.md#index-observation-for-the-public-plan-selector); historical prebuilt tools, not public admission. |
| Stock database controls | Go v1.0.0-rc1 and Rust v0.20.0 both observed the two active posting sets. Current Go v1.2.0 passed logical reopen and indexed work; a separate reader verified the physical sets and both directions of the ID mapping. | **VERIFIED**: [compatibility receipts](docs/vive/10-defradb-parity.md#release-pair-for-the-owners-to-decide) and [current-release byte reader](docs/vive/10-defradb-parity.md#check-v120-postings-without-interpreting-lossy-log-output). The original current runner still exited 2; no clean-build or full parity claim. |
| Build capacity | Linux had about 706 GiB free, Windows about 10 GiB. The disk reserve is not met. | **VERIFIED** with `df` during compiler qualification. Recheck both volumes before building. Use only bounded RAM-backed output or a different host until the reserve is met. |

Use the release tag for reproduction, not moving `main`. The earlier
interpreted replay built 867 matched imports; the subsequent compiled
study built 859 distinct modules and linked both native executables.
The compiled regression, scaled control and startup-inclusive runner
exited 0. Those historical experiments did not change public syntax,
optimizer policy or editor defaults. Draft 523 does change accepted source.

## 5. Latest deliveries

- [Draft changes](docs/spec/CHANGES.md) and [migration choices](docs/migration.md):
  explicit signed members, mode names, discarded worker selection and
  indentation. Keep automatic fixes limited to compiler-identified sites.
- [Checkout results through `11e9a6f718`](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8241109460):
  storage selection agreed with 108 direct, 228 indirect, 96 mixed and
  192 nested comparisons. The [package changes](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8240352495)
  passed recursive and family clients,
  provider and linked-worker groups, the package promises proof build,
  108 draft comparisons, shared and cyclic type controls and both readers.
  The approval theorem does not prove the extraction of every condition.
  These checks do not qualify an installed wheel.
  Check all operations in the provider report,
  not just the number of grants. `Operations.paths` starts from the
  selected graph and ends before grant labelling.
  Check the effect of the selected worker, not just the discarded value.
  A sibling field can supply a width without fixing the worker. Distinguish
  precision selection from conversion of an already evaluated number.
  `show FILE#NAME` must select the authored handler. A packed registration
  on a local type does not make the supplier's implementation local.
- [Blood 0.0.26 and 0.0.27](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8210738666)
  and [0.0.28](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8219047995)
  passed the same four public programs against draft 522. On the preview,
  the same definitions cost 301 tokens in Blood, 238 in familiar Vive
  and 185 in compact Vive with both tokenizers. In the separate cold
  scripted exchanges, familiar cost less than compact or structured.
  Neither comparison measures whole-agent success.
- Checked and declared-only `vive show`, offline `vive guide`, typed frame
  diagnostics and `vive migrate` previews are implemented.
  The [archive check](scripts/check_preview_wheels.py) passed for all three
  [preview wheels](https://github.com/vive-code-lang/vive/actions/runs/52881827313).
  Linux x86-64 and macOS ARM64 each passed 41 CPU clients. Linux ARM64
  had installation smoke only. The [source run](https://github.com/vive-code-lang/vive/actions/runs/52881987730)
  passed 166 tests and focused Lean builds. Fresh post-publication Linux
  x86-64 downloads returned 52 on Reference and native and passed SDK smoke.
- The [paired comparison](https://github.com/vive-code-lang/vive/actions/runs/52892426723)
  used 35 build comparisons and 154 runtime cases on each host. Only the
  unallocated macOS job needed a retry. Nine Linux cases were slower in
  both seeds. [PCM and ordering exceeded 5%](https://github.com/vive-code-lang/vive/issues/105#issuecomment-8243142333)
  in both. Unchanged worker text does not establish a placement cause.
  Keep the [earlier comparison](https://github.com/vive-code-lang/vive/issues/105#issuecomment-8187462012)
  separate.
- [Withdrawn candidate `f002e69183`](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8175281278)
  failed one Linux CPU client. A stored or moving function now uses
  its own captured slots. A lexical borrower still cannot lend the
  supplier's place to an unrelated worker. The loan client checks both
  refusal of an ambiguous discard and the explicit `u8` repair.
- [Withdrawn candidate `03893639a2`](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8179783551)
  passed 7 Core fixtures and 26 marked examples but failed the macOS
  mixed-package client. `b4fadd80ad` resolves the temporary root before
  comparing paths or injecting an edit race. Both clients passed with a
  real directory and a symlink on Linux. No compiler or assertion changed.
- [Withdrawn candidate `852d131cca`](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8184808161)
  passed both CPU reports but failed the installed macOS migration trial.
  `9a3ee24b25` and `d295bec9c8` resolve private workspaces before checking
  paths. A symlink in the system temporary path now works; a symlink to a
  user-selected migration package or formatting source remains invalid.

- `0efb707dae`: matched native publication-only comparison; no production patch.
- `607ee43b8e`: constant-byte visitor exposes a wrong logical index across ordinary and refused launches.
- `5ed5d960cf`: frozen equal-length scalar guidance comparison; all eight pairs completed.

- `ec4cb5ee22`: distinguishes anticipation from motion permission. A shared
  suffix is not an avoiding cycle, and all-path reach does not justify
  exposing a refusal earlier.
- `70c9b228d8`: opt-in single-observation snapshot. The independent
  masking observer remains the default and the correctness control.
- `d026ced44`: checked admission adds two private `val` copies. The shared
  signed wrapper passes `[3,4,2]` and returns `[a,b,result,a,b,a,b]` without
  a separate output write. Two mutants keep the correct Boolean but each
  corrupts one restored passed slot; both are rejected. Do not redo this.
- `ee186cd1f`: selected guarded and peeled loop bodies plus the guarded
  division bypass. Reuse the division witness rather than duplicating it.
- `26893e52b` and `49738cf8d4`: the local diagnostic stays read-only; the
  separate arithmetic trial is bounded and does not change authoring defaults.

Older deliveries below retain their producing pins.

- `332665bed` finishes the count-four replay guard. Current composition
  admits historical quota and placement controls as Source-only; the frozen
  runtime histories and four genuine custody refusals remain. See the
  [matched results](surface/tests/resources/count-four/README.md#replay-with-composed-ownership).
- `61ae4740a` moves signed-bits to a separate pinned record observer without
  changing the original record receiver or archived outputs. See the
  [signed-bits replay note](surface/tests/numeric/signed/bits/README.md).
- `8c121458a`, `9f3c7456a3`, `e8a557ea3c`, `afef78de99` and `3903648d19`
  extend the observer and guard updates to the other signed receivers. Replay
  notes under [signed numeric tests](surface/tests/numeric/signed/README.md)
  separate retained generated C from current compiler and Reference evidence.
  The scalar receiver keeps four later Source-only adoptions separate from
  two original static refusals and four wire refusals.

- `358c208ba` added an offline GLM gateway receipt inspector. It verifies
  reported totals and details, retains unknown usage and keeps counters in
  the gateway vocabulary. The repeat and repair probes failed the exact
  JSON-only check. See the [probe record](surface/authoring/acceptance/REGISTRATION.md#direct-gateway-development-probe-2026-11-24).
- `89b639fe8` refreshed serial byte traversal replay guards, preserved the
  frozen forecast and added separate arity and overlapping-window cases.
  The saved historical run recorded 16 Reference, 32 pointer and 32 value-root
  observations, plus the separate wrong-index observations. The release
  asset restores through the [replay guard checkpoint](surface/tests/concurrency/REPLAY-GUARDS.md).
- `3fc0e824e` catalogued the preceding 12 HostReference receiver migrations
  and word-frame replay. The locked reports remain linked from the same
  [replay guard checkpoint](surface/tests/concurrency/REPLAY-GUARDS.md).

### Earlier Surface library delivery

Provider-backed search queries (S-LIBRARY-044) are qualified at Source `9d75688d7`, paired D340/C352, through the wordProviderLeafDAG profile extending S-MODULE-011 (Sol-directed; search deferral lifted). The search facade gains lower, upper, find and bounds over readonly word spans through private named-sum prototypes; all three Core procedures are single-exit total queries and find's Err carries the insertion index. Forty-four focused methods, ninety-two word-span Reference observations and 184 native observations pass, with allocations zero and canary backing intact; all 46 rows reuse frozen indices (16 originals pinned c269f2a13 + 8 windows) with no new numerical holdouts. BREAKING supply change: checking any std.search importer requires the search provider. The hand-written Source binary search is retained at its frozen revision as the packet control; no sortedness proof, performance or parity claim follows. Every facade in surface/std is now either fully exposed or explicitly deferred with a recorded decision. See the [search qualification](surface/tests/stdlib/search-provider/QUALIFIED.md).


## 6. In flight

The [second review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8202981515)
withheld `d6a05ba0b1` over typed and nested discards and SDK selection.
Later reviews withdrew `5cd0fa8e26` and `d081d31233`, including over
[incorrect handler selection](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8205377733)
and [independent product fields](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8205428356).
`b46e23f4bb` was [withdrawn](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8205897884)
after changing only an inactive width changed the active worker's fee.
The [conditional-array review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8208147576)
withdrew `497019f433`. Both hosted runs were cancelled. The replacement
also repairs [receiver resolution](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8208792138)
through captured indices, shared formals and opened fields. Preserve the
opening for delayed yields but not for the next statement outside it.
The [forwarding and cleanup review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8209525706)
withdrew `c589e58d14`. Match a bare range to its actual fragment supplier,
not a shadowing local. Follow exposed fields through their stored parent
and compare the selected disposer even through a generic reexport.
The [open-policy review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8211005874)
withdrew `a470e42b55`. Preserve repeated type arguments when matching
an open receiver. A forwarded scalar loan or measurement supplies the same
value as the written field, even inside an anonymous product.
The [omitted worker and storage review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8211751898)
withdrew `0495751159`. Distinguish a named constructor's independent
default from a type supplied only by an inactive arm. Keep exact exclusions
and caller bounds when following a storage dependency. Charge large type
substitutions before materializing repeated operands.
The [deferred method and local choice review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8212503866)
withdrew `f8c81bc1e9`. Compare a supplied method with the written call,
including defaults shared with siblings inside one match arm. A client can
bind a public method for a new record. Do not drop private cleanup while
that binding is open or enumerate unrelated permutations of its arguments.
The [client override and interface review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8213511425)
withdrew `55238d9c26`. A public policy can acquire its first override in
a client. Associated types for a receiver must agree across repeated and
sibling calls on one interface, not across unrelated interfaces.
The [slice and cleanup review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8213870440)
withdrew `95a51b1005`. Use the authored slice declaration for registration
rights. A default's inferred properties do not constrain a replacement
body. Keep fixed receivers separate from open client choices, and preserve
every distinct public operation on recursive provider paths.
The [live resident review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8214686185)
withdrew `07698f59e1`. An override can remove a fault but cannot erase
the caller's own requirements. The [implicit hook review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8215187800)
withdrew `5d00eea91e`. Keep storage dependencies distinct from executable
fault edges. Check repeated policy selections, literal ranges, byte layouts
and worker permissions against admitted and refused clients.
The [selected frame review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8215967173)
withdrew `6baeb17904`. An erased dispatch key is not a stored resource.
Test the worker with and without unrelated bindings. During discarded
match selection, a typed scalar sibling must not hide the worker
supplied to another field. Keep both field and arm orders in coverage.
The [projection and forwarding review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8217045162)
withdrew `31d91f7ac6`. Keep concrete byte windows checked through
specialization. Determine storage from slots even with a partly known
type tuple, without expanding unrelated recursive permutations.
A shared input can equate open results. Identical defaults cannot.
The [competing default review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8218480066)
withdrew `c206a0ddda`. Do not publish an unconditional permission based
on one exact binding. Check inspection and dormant guards on the selected
worker, and nested input fields on both independent and linked results.
The [receiver and widening review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8221796209)
withdrew `8b89c1c073`. A helper can supply a native type even for a
plain receiver. Check the caller and each site through source and packed
reexports. A wider discarded peer must not change the worker already fixed
by an explicit argument or a retained field.
The [nested input and dispatch review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8222853611)
withdrew `8e8bb0c705`. Check a repeated variable inside a single formal
as well as independent siblings. A missing selection cannot mask a
known fault elsewhere. Compare cold and warm reexports, including a
helper entered with equal arguments that separate after a backedge.
The [recursive approval review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8229496122)
withdrew `00a4f59686`. Check complete method tables as well as missing
selections. An unguarded method can reach a different helper application
when a caller fixes its receiver. Compare the caller's original expressions,
but use the refined tuple to check exact overrides and displaced defaults.
The [storage and family review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8232162219)
withdrew `7eb436b462`. Bound storage traversal on complete selections.
Preserve each operand shared by all remaining routes, including positions
established through nested equations. Do not assign open operands to
make a replacement match.
The [default and constructor review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8236147724)
withdrew `04ade34253`. Compare a moved guard and its binding under
the same established equations. Retain both the shared names and
the bounded common shape on the remaining routes.
The [combined dispatch review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8236976322)
withdrew `008526e1c2`. Distinguish whole operands from their private
fields on every active visit. A larger orbit must still check new
obligations after it crosses the separate-visit limit. See the
[package review limits](core/spec/SPEC.md#vc-012).
The [correlated override review](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8240387143)
withdrew `ac8bf0704c`. Keep the complete key for each selection, not
one combined key for independent calls. The replay limit is per observed
tuple. Partial or conflicting inverse keys can require a wider search.

None of those withdrawn wheel runs qualified the published preview.
[Four independent reviews](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8241230104)
and the [two-host disposition](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8243422204)
apply only to `f858076eb0`.
The [historical placement replay](https://github.com/vive-code-lang/vive/issues/105#issuecomment-8175365656)
used the original revision pair but not the requested EPYC 7763.
No model cohort is frozen. Separate
workstream threads on the project board cover the November 24 evidence
transfer and issues #25, #75 and #76. Consult the issue comments as well as
the board before starting or repeating an experiment. Request an identified
reviewer or a recorded deferral when the decision owner is unavailable.

## 7. First action and roadmap

**First action: resolve the [independent study hold](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8205558393)
with the evaluation owners before enrolling any task.** Item 4 below
lists the missing decisions and metering evidence. Do not substitute
reviewers for measured agents or use public examples as held-out tasks.
[Preview publication](https://github.com/vive-code-lang/vive/issues/520)
is complete. A different compiler needs fresh [release checks](docs/spec/CPU.md#release-checks).

**Earlier research:** check for the historical November 24 count-four packet
or a recorded owner decision (items 2-5 below). Without either, do not
repeat completed experiments. The [publication-only comparison](benchmarks/results/2026-12-12-editor-publication/README.md)
reduced duplicate reports but missed the latency gate. The length-matched
guidance cohort tied on every task. Keep both defaults unchanged.

**Core: no new placement rule follows from this result.** If a real worker
needs to move a fallible operation, record the expected observable write
prefix on success and refusal first. Compare original vs proposed placement
on that worker. Without such a use case, leave the optimizer unchanged;
the bounded classifier is not a termination or native refinement theorem.

**Longer queue: confirm status with the owning plan or issue first.**

1. Requalify signed numeric receivers only if a new integration revision
   needs a matched executable replay; do not redo Pi-Sol's producing run.
   Replay scalar first, then bits, divmod, shifts, counts, product, outcomes
   and records on a matched host. Preserve outcome cohorts, portable product
   repeats and mutation exits. The separate direct Core disjoint-byte comparator
   **is complete**: verified 14 current Reference rows against the independent
   tape; the receiver reported 32 fresh O0/O2 native observations, including
   four genuine Linux launch refusals. Private packet digest
   `b5bef183c8147375f5ccb2c21116df72b2871aa8794e4f6cb643ccf104274572`.
   No new signed receiver integration warranted a numerical rerun.
2. November 14 count-four archives: saved readers both exited 0 without
   target reruns. November 24: the aggregate records three original guard
   failures and three corrected passes. The six raw reports and original
   reader were requested from their custodian, not received. Verify the
   transferred bytes and replay that reader; do not substitute November 14.
3. For [#75](https://github.com/vive-code-lang/vive/issues/75), the Surface
   and Core owners must choose whether to port the preserved standalone
   `traverse data with mark;` prototype, select another interface, or defer.
   Its fixture comparator applied at `0bc0789439`, but the selector patch
   failed on 13 paths. The candidate drops the visitor return; retain the
   actual entry-argument tape, zero and truncation mutations, exact loan
   bounds and no-retry-after-join checks. See the [port note](surface/tests/libraries/scoped-traversal-bridge/README.md#choosing-a-public-admission-point).
4. For [#76](https://github.com/vive-code-lang/vive/issues/76), six independent
   authors prepared [24 private briefs](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8199991118).
   The [earlier preflight](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8202253697)
   exercised 48 handwritten controls, 48 mutants and 24 broken starters.
   Later independent reviews separated read-only authority and modeled
   provider observations from real native effects. The [preview wheel
   preflight](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8242856147)
   matched all 120 expected classifications on the same reviewed inputs.
   That is grader qualification only, with zero scored attempts.
   [Access and maintenance reviews](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8205558393)
   still withhold measurement. Do not silently replace tasks, lower the
   required observations or drop unbalanced cases. The owners must settle
   comparable retrieval, library access and the terminal deliverables,
   qualify both meters and freeze the study before generation. The 22 scalar
   responses passed all 88 same-response counter comparisons, but none is
   original stdout from the pinned Opus configuration. GLM still needs
   confirmed same-request cold, cached and interrupted observations.
   Apply all three registered 0.50 ceilings, including failure-inclusive
   tokens per accepted task, plus independent behavior and success checks.
   See the [registration protocol](surface/authoring/acceptance/REGISTRATION.md#report-without-hiding-the-difficult-cases).
5. For [#25](https://github.com/vive-code-lang/vive/issues/25), ask both
   leads whether to adopt the [measured Go rc1/Rust v0.20.0 release pair](docs/vive/10-defradb-parity.md#release-pair-for-the-owners-to-decide)
   or require clean builds, and who will maintain the corpus and posting
   observer. Do not rerun the successful compatibility lane to answer an
   ownership question. The v1.2.0 byte reader now checks both closed store
   copies; decide whether the port's corpus maintainer will own it. Keep
   the application acceptance decision and FFmpeg qualification separate.

The [paired specification closeout](docs/surface-core-plan.md#4-close-the-paired-specification)
records reader parity, deliberate source review, current-tool evidence and
open interface decisions as separate gates. Earlier D341/C353 reader
checks and the focused #517 probes retain their own pins; neither replaces
matched executable-backed component suites.
Use the recorded path groups for shared source review; an old count-four
build is not current executable evidence.

The language effort finishes when the agreed public contracts admit and lower
through current tools, their independent behavior and refusal cases pass,
and the accepted application and authoring cohorts meet the documented gates.
Carry unresolved production compiler, proof and deployment claims separately
until their own evidence exists.

## 8. Sources and recovery material

Set `ROOT=$(git rev-parse --show-toplevel)` in the worktree. `$ROOT` paths
are absolute on any clone. The measured local path uses a literal `~~`.

| Material | Location |
| --- | --- |
| Instructions and coordination | `$ROOT/AGENTS.md`, `$ROOT/docs/agent-coordination.md` |
| Research corpus, plan and receipts | `$ROOT/docs/research/math-corpus-coverage/README.md`, `$ROOT/docs/surface-core-plan.md`, `$ROOT/docs/research/math-corpus-coverage/experiments.md` |
| Research fixtures | `$ROOT/core/tests/integration/loop_plans/ValidateMotion.lean`, `$ROOT/core/tests/integration/loop_plans/motion-placement.vive`, `$ROOT/surface/tests/editing/diagnostic-islands/compare.py` |
| Runners and pin | `$ROOT/docs/research/math-corpus-coverage/check_motion_placement.py`, `$ROOT/docs/research/math-corpus-coverage/check_signed_predicate.py`, `$ROOT/core/lean-toolchain` |
| Owning state and contracts | `$ROOT/core/PLAN.md`, `$ROOT/surface/PLAN.md`, `$ROOT/surface/STATE.md`, `$ROOT/surface/PROGRESS.json`, `$ROOT/core/spec/SPEC.md`, `$ROOT/surface/spec/SPEC.md` |
| Evidence and scratch rules | `$ROOT/docs/artifacts/README.md`; no live task logs to inherit. Record new disposable logs under a task-owned `/tmp` directory before growth. |
| Optional machine context | `$ROOT/.local/LOCAL_AGENTS.md` if installed. A fresh clone need not have it; do not rely on private history or harness memory. |

## 9. Working method

Read before claiming. Freeze independent cases, select a bounded profile,
implement in isolation, run the relevant admission, Reference and actual
native checks, and inspect each exit and receipt. Review shared boundaries
with their owners. Fetch before publication, verify each outgoing Conventional
Commit subject, then send an attributed board update and read it back.

## 10. Skills and tools

Use `handover-pick` in the receiving skill catalog, or follow the state and
steps directly from a shell. Read current workstream claims using the
configured Discord connector. If unavailable, use the machine-local pointer
or ask the owner to relay an overlap notice; use serial review without
subagents. The following pickup commands do not change checked-out files:

```sh
root=$(git rev-parse --show-toplevel)
git -C "$root" fetch origin main
git -C "$root" status --porcelain=v1
git -C "$root" rev-list --left-right --count HEAD...origin/main
git -C "$root" show origin/main:HANDOVER.md
git -C "$root" show origin/main:core/tests/integration/loop_plans/ValidateMotion.lean
```

Use the pinned Lean toolchain and imports built from the compiler revision
being tested. Keep host Clang first on `PATH` for generated C. For Surface,
build the corresponding `surfaceCompiler` on a host with sufficient space.
The [study README](surface/tests/editing/diagnostic-islands/README.md#reuse-one-parsed-module)
describes the equivalent private launcher options used for the RAM replay.

```sh
root=$(git rev-parse --show-toplevel)
cd "$root/core"
lean=$(lake env which lean)
LEAN_PATH="$(lake env printenv LEAN_PATH)" python3 -B "$root/docs/research/math-corpus-coverage/check_motion_placement.py" "$lean"
cd "$root"
python3 -B surface/tests/editing/diagnostic-islands/check.py
python3 -B surface/tests/editing/diagnostic-islands/compare.py --extra-functions 20 --rounds 3
```

## 11. Gotchas

- The original checkout is historical. A prebuilt binary hash identifies that
  executable, with source association established separately.
- The widened callback mutation adds a formal and leaves the call short by
  one actual. It reports `S_ARITY` before the view checks. The same-arity
  repeated-root control exercises `S_VIEW`. Preserve both controls and the
  original forecast when reading old reports.
- The configured GLM Chat Completions route returned the exact model label.
  The `codex-glm` launcher's Responses preflight exited 1 at handover. Use the
  private recovery note for the working route. Distinguish the reported model
  from backend attestation and saved counters from task success.
- Checked admission inserts two extra `val` copies. Inspect the admitted
  instructions and slot numbers, not just emitted Core text. A write to a
  `val` formal may touch only a private copy, not a returned physical slot.
- Repeatedly unfolding bounded `exec` timed out during the shared proof.
  Compose opaque one-step lemmas and use the existing whole-argument call
  theorem instead. The prior RAM cache and service are already retired.

## 12. Decisions requiring owners

[Owner direction](https://github.com/vive-code-lang/vive/issues/520#issuecomment-8199708257)
authorizes independent Astra 6.3 maximum-effort review. Joint-owner
consultation was optional for this experimental preview. The recorded
approval does not authorize a permanent syntax lock.
Retain the [public study exclusions](https://github.com/vive-code-lang/vive/issues/76#issuecomment-8186924179);
no withdrawn compiler or earlier measurement qualifies a replacement.
The [public comparisons](surface/authoring/README.md#what-the-public-controls-distinguish)
are not held-out results. Independent grader custody, terminal cancellation
accounting and a separate study freeze remain mandatory.
The bounded research deliveries need no additional user decision. The
historical raw transfer and project acceptance gates are distinct. Recheck:
Jeff/Core owns writable Plan admission (`#75`); the DefraDB owners approve
the baseline and parity oracle (`#25`); the evaluation owners freeze the
cohort roster and metering (`#76`). Host maintenance remains an owner action.

## Historical research checkpoints

Statuses and proposed next actions in these dated notes apply only to
their producing revisions. Section 7 supersedes them; run counts below
are historical claims, not new qualification.
The pre-refresh checkpoint, including its earlier state table, is retained
as `HANDOVER.md` at `d026ced44`.

## November 28, 2026 - complete shared signed Reference frame

- Canonical pickup was `49738cf8d4`. The original local checkout was clean
  but historical; no changes were taken from it. The source-matched,
  RAM-only Lean import replay rebuilt 513 modules and reused 58.
- The [complete shared-value receipt](docs/research/math-corpus-coverage/experiments.md#prove-the-generated-shared-signed-reference-frame)
  proves the generated checked `compare_value` via actual whole-argument
  execution and restoration. The wrapper has seven physical slots,
  including two Core-inserted `val` copies. Both retained-formal mutants
  preserve the Boolean but corrupt one restored caller slot and are refused.
- Lean 4.19.0 and Clang 18.1.8 matrix exit 0: 177 Surface, 295 Reference,
  590 native, and four bounded proof shapes with complete frames (three
  inline, one shared). No compiler implementation or maintained spec change.
  The shared branch, failure and consumed-input cases remain unproved.
- Next run the [loop-motion anticipation experiment](docs/surface-core-plan.md#6-core-prove-one-projection-step-against-the-actual-reference-machine).
  The existing guarded divider already covers the bypass refusal; distinguish
  cycles, calls, and reaching definitions without permitting new fallible moves.
  Windows backing-volume headroom at pickup was below 1 GiB; do not start
  a disk-backed compiler rebuild.

## November 28, 2026 - arithmetic guidance and one local diagnostic edge

- Canonical pickup was `69529680a0`. The compiler source did not change
  in this slice. An initial RAM replay exited 1 on the memory guard; the
  resumed replay reused 212 builds, made 291 more and passed the focused
  checks. Do not repeat the old disk-backed build. Windows host headroom
  was only 2.4 GiB at pickup.
- The [checked arithmetic comparison](docs/research/math-corpus-coverage/experiments.md#compare-an-executed-checked-arithmetic-example)
  passed all qualification controls. Diagnostics alone solved 2/4
  initially and finally; the example arm solved 3/4 initially and 4/4
  finally. Keep this separate from the earlier typed-preview comparison.
  Both original transcripts restore through `surface-payload-repair-cohorts`.
- The [local-call observer](docs/research/math-corpus-coverage/experiments.md#distinguish-one-blocked-local-caller)
  passed its current checker and CLI qualification. It distinguishes one
  callee error from a caller whose body check did not run. Ordinary
  checking, default independent observation, and revision gates remain.
- Next use the [shared-call plan](docs/surface-core-plan.md#6-core-prove-one-projection-step-against-the-actual-reference-machine).
  Current generated `compare_value` passes two live copies and its exact
  vacant output slot. The generated Reference probe passed three rows.
  Specialize the existing whole-argument execution theorem and prove
  that slot restoration; no complete shared-frame proof is claimed yet.

## November 27, 2026 - payload trials, diagnostic islands, and inline proof

- Canonical `main` was `3bc48fab2` at pickup; the historical local checkout
  was 27 commits behind and retained only as a source-matched cache input.
  The previous worktree and scratch were already gone. The RAM-only
  compiler replay resumed after a memory guard; no disk-backed build ran.
- In the [four new payload pairs](docs/research/math-corpus-coverage/experiments.md#compare-fresh-payload-only-repairs),
  both arms accepted 2/4 initially and 3/4 finally. The eight accepted and
  eight rejected controls, 84 control observations, seven shared-example
  observations, and six model answers with 64 observations are distinct.
  Keep typed metadata opt-in. Next compare an executed example of ordinary
  checked arithmetic to diagnostics alone on fresh tasks.
- The [independent diagnostic observer](docs/research/math-corpus-coverage/experiments.md#localize-independent-surface-return-failures)
  located two real errors without changing source and preserved the original
  whole-check result, exact coordinates and blocked-ancestor distinctions.
  The actual CLI exited 0 and refused a stale revision with exit 2.
  Cross-function dependence, providers and any executable recovery remain
  outside the observer.
- Three [complete inline Core frames](docs/research/math-corpus-coverage/experiments.md#prove-complete-inline-signed-reference-frames)
  now prove actual Reference path, physical exit slots and unchanged memory.
  The Lean/Clang matrix exited 0: 177 Surface, 295 Reference and 590 native
  observations, plus eight rejected mutants and two separate-return controls.
  The shared path still has its local theorem only. Next isolate the
  retained-input call, exact actuals, restore, and vacant result destination.

## November 27, 2026 - revision-bound scalar payload splice

- The [fixed splice controls](docs/research/math-corpus-coverage/experiments.md#splice-a-fixed-payload-without-reprinting-its-context)
  exited 0: four repairs accepted by the ordinary writer, 201 Reference
  observations, exact byte preservation, delimiter and revision controls,
  and a provider-bound fresh/stale handoff. Actual CLI exits were 0 for
  composition and 2 without a revision. The original preview controls
  still pass. This was not another model cohort.
- Continue with independent diagnostic localization or a new matched
  payload-only cohort, then qualify whole inline scalar frames in Core.

## November 27, 2026 - Core signed Reference bridge

- The [local Reference theorem](docs/research/math-corpus-coverage/experiments.md#connect-checked-predicate-sites-to-reference-steps)
  derives the actual `advance` successor at a witnessed site when both
  operands read their biased words. It covers old-slot selection including
  aliases, memory and stack preservation, not the full graph projection.
- The focused replay exited 0: 118 Surface-driver, 236 explicit Reference
  and 472 Clang observations, four witnessed shapes and six rejected
  admitted mutants. Both theorem reports use only the standard three axioms.
- Next prove slot-environment agreement through a whole inline frame before
  extending to shared-call restore or using the projector for admission.

## November 27, 2026 - read-only Surface return draft

- Reconciled the canonical signed-predicate base `dfe720bb6` in isolation.
  Earlier research and maintenance transfers were already upstream.
- The [typed-draft study](docs/research/math-corpus-coverage/experiments.md#preview-a-scalar-surface-return-without-executable-holes)
  exited 0: six previews, eight accepted control repairs, 223 Reference
  observations, and seven independent refusals. The real writer accepted
  a fresh provider-bound revision and rejected it after a private body edit
  without a public interface change. The CLI accepted the exact coordinates
  and rejected the adjacent ones without changing input bytes.
- Three complete model pairs produced one typed-accepted result and none
  for text. Keep it opt-in. The whole-body contract exposed formatting and
  branch placement failures; [the next Surface studies](docs/surface-core-plan.md#5-surface-separate-recovery-evidence-from-a-repair-suggestion)
  separate recovery, nominal examples, and repair mechanics before any
  grammar or authoring decision.

## November 27, 2026 - checked signed predicate validation

- Confirmed canonical base `74aa0006e` in isolation, with the earlier
  lookup and motion pilots already present. The original checkout was behind;
  no maintenance transfer or historic patch required replay.
- The [signed predicate pilot](docs/research/math-corpus-coverage/experiments.md#qualify-a-signed-predicate-against-its-checked-export)
  exited 0: four current checked exports, 118 Surface-driver observations,
  236 explicit Core Reference observations, 472 Clang observations and six
  admitted mutants rejected by the projection. The theorem covers the scalar
  projection, not the graph-to-projection bridge or native execution.
- Inlining inserts real temporary-slot clears; shared branch exports may
  express true as fall-through. The check models the former and mutates the
  latter into explicit swapped edges, not merely swapped result constants.
- The next step at that checkpoint was the separate typed-draft experiment.
  Its executed outcome is recorded above.

## November 26, 2026 - Surface lookup and Core motion validation

- Reconciled canonical `bc0b2c186` in isolation. The preceding two
  experiments were already upstream; the original checkout did not have
  those commits. No replay of historic patches was needed.
- Both new [focused checks](docs/research/math-corpus-coverage/experiments.md#refresh-a-missing-surface-lookup-after-retargeting)
  exited 0 with pinned Lean 4.19.0 and Clang 18.1.8 on x86-64 Linux.
  Surface has 23 current cold/warm rows plus local-shadow invalidation in
  a resolver-only collision; the microbenchmark does not justify enabling
  a cache. Core checks the actual selected guarded and peeled speed bodies.
  Passing `-O0` is scalar evidence, not evidence of selected motion.
- The next studies at this checkpoint were signed predicate lowering and
  a separate typed-draft repair comparison. Keep both opt-in.
  No grammar, paired lock, host ABI, optimizer default or authoring gate
  changed.

## November 26, 2026 - decision receipts and explicit wide arithmetic

- Reconciled from canonical `9f9c8a7f4`, not the older original checkout.
  The maintenance consolidation and preceding pilots were already upstream.
  No old transfer patch needed replay.
- The [receipt and arithmetic pilots](docs/research/math-corpus-coverage/experiments.md#revalidate-a-closed-decision-receipt)
  each exited 0 on pinned Lean 4.19.0. The receipt runner's checked raw-Core
  locations use `path:line`, and the exit mask includes retained input
  slots. Signed Surface wire inputs outside the JSON safe-integer range are
  decimal strings. Native controls used Clang 18.1.8 on x86-64 Linux.
- Next start with the [two-edit Surface lookup and Core placement validator](docs/surface-core-plan.md#research-follow-ups-after-the-bounded-pilots).
  At that checkpoint these were unrun proposals. Keep signed lowering and
  typed drafts separate; existing authoring and paired-spec gates remain.

## November 26, 2026 - refusal and publication experiments

- Reconciled canonical base `d8cdd2042` in a separate checkout. The original
  checkout was behind; it is not the current result. The maintenance
  consolidation and the first two pilots below are already published work.
- [Surface refusal expansion and Core scatter prefix](docs/research/math-corpus-coverage/experiments.md#expand-a-refusal-diagnosis-without-choosing-a-repair)
  passed the two focused checks on pinned Lean 4.19.0. Core's check used
  Clang 18.1.8: five Reference traces, 20 native endpoints and 20 emitted-C
  traces. A publish/restore mutation passed endpoints but failed the store
  oracle at `-O2`. Do not expect grouped execution when compiling at `-O0`.
- Surface reports the selected ordinary provider `Err(0)` path and an exact
  LIFO conflict, not returned-owner lineage or a proposed repair. Core's
  recorder covers this one fixture, not untouched binary event order.
  No change to syntax, admission, optimizer selection, or spec locks.
- The next research choices are [negative-dependency receipt reuse and explicit wide arithmetic](docs/research/math-corpus-coverage/proposals.md#5-evidence-reuse-keyed-on-what-a-decision-actually-depended-on).
  Retain cold replay and intermediate trap/refusal as independent controls.

## November 26, 2026 - maintenance consolidation

- Canonical `main` incorporated Pi-Sol's process-group test fix `3ff0527ef`,
  zero-reserve guide correction `4e54fe1fd`, and fixture-oracle inventory
  `bc9f33699`. The validation drafts are superseded; do not replay them.
  Four focused Linux process-group tests passed again on the consolidated
  base. Pi-Sol's reader check is a separate receipt for D341/C353.
- The signed replay/API candidate `5356533fb`, VC-013/spec candidate
  `38365f34c`, one-join comparator `1eeeb9f09`, and traversal selector
  `1a7745fa1` were recovered from checksum-verified bundles. The stdlib
  placement-evidence patch was recovered separately. Consolidated the
  reviewable portions once:
  - `2fbf07c28` documents current hash placement and consuming collection
    exits. Both paired editions reproduce byte-for-byte; all six added
    reference targets resolve.
  - `99e5db2bd` restores exact Surface `api` stdout, not request framing
    or fingerprint input. All nine focused full-word component tests exit 0.
  - `bf96babbf` rejects grouped ambient IEEE naming collisions before C
    publication. Nine native-driver/Clang controls match expected exits.
  - `2a00f5310` corrects borrowed host and traversal evidence statements.
    Both paired editions reproduce byte-for-byte. The word-facing `root32`
    C and Rust emission has the corresponding environment checks.
  - `9fe9b772d` separates signed Source/producer adoptions from refusals.
    All 16 bounded controls reproduce, with no new native histories.
    Pi-Sol's complete nine-receiver matched results remain separate
    evidence at the producing base/candidate.
- The traversal design, comparator and selector stay preserved but not
  adopted without syntax/profile approval for [#75](https://github.com/vive-code-lang/vive/issues/75).
  The ordered-loop evidence is read-only for Core owners, not a queued
  commit. No lock or publication of raw private evidence.
- The [Core frontier and Surface owner-origin pilots](docs/research/math-corpus-coverage/experiments.md)
  passed 19 focused Reference/native comparisons on the consolidated base.
  They are opt-in reports only. The existing optimizer already proves the
  positive bounds control. No new syntax, provider authority, guard-elision
  rule, spec lock, or broader qualification follows.

## Prior deliveries

Earlier slice deliveries and their retained evidence, newest first. Statuses
refer to their producing checkpoints.


### S-LIBRARY-043 (D339/C351): checked hashmap entry procedures

Checked hashmap entry procedures (S-LIBRARY-043) are qualified at Source `376eccd5a`, paired D339/C351, through the Sol-directed flat-outcome ruling and the wordViews reference adapter (7cf279a1c, edit-owner requirement 376eccd5a). remove_entry and take_entry return the stored key and value through the flat Removal named outcome; remove_entry adapts one copied scalar onto one loan-free retained ref<word> formal with the copy-then-borrow closing on both edges; take_entry binds through the plain word path. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six histories cover displaced wrapped-chain residents, missing-key refusals with the map unchanged, full-word boundary take_entry pairs with distinct key and value words, reinsertion, a mixed composition over the backshifted chain, and initialization refusal. Neither procedure allocates. An independent blind audit matched all six rows and the backshift arithmetic. See the [entry-procedure qualification](surface/tests/stdlib/hashmap-remove-entry/QUALIFIED.md).


### S-LIBRARY-042 (D338/C350): provider-backed bytes comparison

Provider-backed bytes comparison (S-LIBRARY-042) is qualified at Source `534a7da56`, paired D338/C350, through the S-MODULE-010 provider-leaf extension landed at `1588fa3ff`. The bytes facade gains equal and compare via private named-sum prototypes (the std.utf8 pattern); both Core procedures are single-exit total queries and the nullary Err arms are unreachable. Twenty-nine focused methods, twelve byte-tape Reference observations and 24 native observations pass, with allocations zero and canary backing intact. Six histories cover identical fills, a differing prefix, length-ordering with a shared prefix, an empty pair, and both unsigned boundary directions. BREAKING supply change: checking any std.bytes importer now requires the byte-order provider, admitted through the new graph profile. An independent blind derivation matched all six rows and the final byte arrays; the Sol audit reproduced the rows and demonstrated the original graph narrowing that the profile resolves. Search stays deferred by decision (its Words provider-graph profile needs separate review). See the [comparison qualification](surface/tests/stdlib/bytes-comparison/QUALIFIED.md).


### S-LIBRARY-041 (D337/C349): checked deque remainder verbs

Checked deque remainder verbs (S-LIBRARY-041) are qualified at Source `406528072`, paired D337/C349. They reuse the existing Core ring operations; no compiler, Core or ABI change. Seventeen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover full wrapped-ring rotations in both directions through the head-only path with the zero-count and count-equals-length boundary no-ops and over-length refusals, swap_remove_front and swap_remove_back through the wrap with displaced values, an index-equals-length boundary refusal and surviving-order readbacks, make_contiguous with its no-op paths, suffix truncation with a beyond-end no-op, clearing and reusing the retained backing, and initial-allocation refusal. The clear Err arm is unreachable for this checked word binding. Every facade in surface/std is now either fully exposed or explicitly deferred with a recorded decision. Remaining Core-transport questions (nested named-sum Result payloads beyond the entry procedures, anchored iterators, drain resources) are recorded as Jeff's-team design work. Surface continues with reviews, cross-slice audits and coordination.

The S-LIBRARY-043 landing's copy of this checkpoint additionally recorded: The bytes facade supply adoption landed under the byteProviderLeafDAG profile (S-MODULE-010 extension). Remaining within Surface ownership: the search facade stays deferred by decision (its Words provider-graph profile needs separate review per the Sol ruling), and the owned_hash_map entry procedures need the outcome-shape decision posted on the board (named-sum Result payloads vs package migration) before the wordViews binder work can land. Both gates are with Jeff's team; no further unilateral surface slices are planned.


### S-LIBRARY-039 (D335/C347): checked vector edit verbs

Checked vector edit verbs (S-LIBRARY-039) are qualified at Source `9e38926c9`, paired D335/C347. They reuse the existing Core buffer operations; no compiler, Core or ABI change. Sixteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover swapping the first and third residents on an exact-fit backing with a refused out-of-range swap leaving contents unchanged, clearing and reusing the retained backing, truncating a suffix with survivors readable in order, a beyond-prefix truncate that leaves the vector unchanged, boundary index swaps on a fuller vector, and initial-allocation refusal. Vector init records exactly the requested capacity. Core names the swap formals i and j and truncate's formal length; scalar matching is by name. An independent blind derivation is pending at publication; the Sol audit matched all six rows by hand. See the [edit-verb qualification](surface/tests/stdlib/vector-edits/QUALIFIED.md).


### S-LIBRARY-038 (D334/C346): checked deque capacity reservation

Checked deque capacity reservation (S-LIBRARY-038) is qualified at Source `e828dff43`, paired D334/C346. It reuses the existing Core reserve policy; no compiler, Core or ABI change. Fifteen focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a ring-straddling reservation with every resident readable after the low-run move, the wrapped-addition and doubling-guard refusals with the identical ring preserved, an exact target plain rounding would miss, allocation-free no-op reservations, the zero-additional and wrapped-required edges, and initial-allocation refusal. An independent blind derivation matched every tuple and attempt count; one authoring slot-budget trim is recorded. See the [reserve qualification](surface/tests/stdlib/deque-reserve/QUALIFIED.md).


### S-LIBRARY-037 (D333/C345): checked word-map clearing

Checked word-map clearing (S-LIBRARY-037) is qualified at Source `75ffcce30`, paired D333/C345. It reuses the existing Core drain; no compiler, Core or ABI change. Eleven focused methods, ten Reference observations and 30 native observations pass across both call modes, including ASan+UBSan. Five new histories cover clearing a small table and reusing its retained backing, clearing after a growth rehash with capacity retention, clearing an already empty map, clearing full-word boundary keys, and initial-allocation refusal - the packet's only refusal history, because the Core drain requests no allocation and the clear Err arm is unreachable for this binding. An independent blind derivation and the Sol audit both matched every tuple and attempt count. See the [clearing qualification](surface/tests/stdlib/hashmap-clearing/QUALIFIED.md).


### S-LIBRARY-036 (D332/C344): checked word-map capacity management

Checked word-map capacity management (S-LIBRARY-036) is qualified at Source `5611906b7`, paired D332/C344. It reuses the existing Core reserve and shrink frames; no compiler, Core or ABI change. Ten focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover a reserve-driven rehash with retained contents and values, the exact doubling-guard refusal, shrink after growth back onto the eight-bucket floor, a denied shrink that preserves the grown table, no-op shrink requests at the live limit, and initial-allocation refusal. An independent blind derivation matched every tuple, mask and attempt count; two derivation corrections made during authoring are recorded in the freeze commit. See the [capacity qualification](surface/tests/stdlib/hashmap-capacity/QUALIFIED.md).


### S-LIBRARY-035 (D331/C343): checked word-map membership and emptiness

Checked word-map membership and emptiness (S-LIBRARY-035) is qualified at Source `4b4ff06ac`, paired D331/C343. It reuses the retained probe and view frames; no compiler, Core or ABI change. Nine focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover the membership lifecycle from an empty map, both sides of a wrapped probe chain, allocation-free probes at full live capacity, full-word key and value boundaries, initial-allocation refusal, and membership across a growth rehash with a successor probe. Both queries are total on their single ok exit and their declared Err arms are unreachable, reusing Refused(0) like the vacuous len and capacity arms. An independent blind derivation matched every tuple, hash placement and attempt count. See the [membership qualification](surface/tests/stdlib/hashmap-membership/QUALIFIED.md).


### S-LIBRARY-034 (D330/C342): word-map upsert

Word-map upsert (S-LIBRARY-034) is qualified at Source `75f53de11`, paired D330/C342. It reuses the existing retained edit frame; no compiler, Core or ABI change. Eight focused methods, twelve Reference observations and 36 native observations pass across both call modes, including ASan+UBSan. Six new histories cover in-place replacement with an insert-only duplicate guard, a wrapped-chain displaced replacement with removal after upsert, absent-key insertion with retained peer and capacity, full-word key/value boundaries, initial-allocation refusal, and growth refusal on a filled and on a zero-reserve map. The first frozen-candidate draft returned Unexpected on every success history and its Reference output is retained separately. See the [upsert qualification](surface/tests/stdlib/hashmap-upsert/QUALIFIED.md).


### S-LIBRARY-033 (D329/C341): copied word-map removal

Copied word-map removal (S-LIBRARY-033) is qualified at Source `2961679cd`, paired D329/C341. It uses the existing retained owner frame. Seven focused methods, six Reference observations and 18 native observations pass across both call modes, including ASan+UBSan. Three new histories cover a wrapped probe chain, full-width keys and allocation refusal. The first focused run exits 1 because its generated file was placed one directory too deep for its relative imports. The corrected run and retained failure have separate receipts. See the [removal qualification](surface/tests/stdlib/hashmap-remove/QUALIFIED.md).


### S-LOAN-007 (D328/C340): scalar resident readonly reference adapter

S-LOAN-007 adapts one explicit numeric value to a genuine retained readonly
Core refword at a private registered resident producer. A copied home and local
query reference close before BOTH Source arms; fresh output remains borrowed
only from the exact owner. Existing certificates, custody and native ABI remain.
std.hashmap.get uses this adapter behind a copied Value/Empty result. No caller
address syntax or arbitrary provider fault/purity guarantee. Paired D328/C340.

Actual five-tool build exits 0 in 192.457 seconds; 37 focused methods exit 0 (27.179 unittest / 27.729 supervised seconds). Runtime/supervisor exit 0 in 27.307 seconds: 44 commands, 20 Reference and 60 native observations, four maps and 12 retired ELF hosts. Ordinary O0/O2 completes first (36 commands, 20 Reference, 40 native, eight hosts), then separate O1 ASan+UBSan (eight commands, 20 native, four hosts). Five exact old hash-map case/output objects are reused, zero new histories. Added empty/present/missing/MAX/duplicate-value and scalar-snapshot assertions observe copied get without inventing new input/output cases. Original Source unsupported-reference refusal and malformed-header versus corrected legal/early-home-drop Core controls retain their own receipts. Genuine catalog mappings and selected typed guards do not establish arbitrary provider purity/hard-fault cleanup, general key families or a native lifetime theorem. Last successful accumulated full remains 3108; failed 3133 and its separate corrected 16-method focus remain distinct. The first focused run exits 1: two prior negative expectations named the wrong diagnostic stage. The earlier runtime report has 21 commands and no final exit; the completed run is separate.

| Material | Revision |
| --- | --- |
| Frozen reused-map packet | `b77fbc4c3b46b0d8300a7c0bd8f35c83a2d10a85` |
| Compiler implementation | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Library source | `bc6e032646dafb6e61bd804437c233744cefbeb9` |
| Runtime source | `4243565258b79d4b16ada1530d02487700726494` |

All 12 owned ELF hosts retired: 1134592 allocated bytes (1099384 logical bytes) recovered. No Cargo output was created by this cohort; retain the active Lean compiler cache.

[Qualification](surface/tests/resources/scalar-reference-residents/QUALIFIED.md) separates exact old map histories, additional lookup assertions, corrected controls and actual lifetime checks.


### Accumulated batch regressions

The latest 3133-method accumulated attempt exits 1 at source `c646dcf43d1702fcb1dca9ee153bcbd0f054c115`: one
historical count-owner expectation fails, with no errors or skips. All 9399
lifecycle events are retained. It expected a global one-owner limit where
S-ITER-005 now applies the count cap to actual count-bearing functions.
The separate test-only adoption focus passes 16 methods at
`e4542e9c9c88da690580c3e63e501ea9ff75bad9`; it does not make the failed full a pass.
Compiler tools remain `588ee8bc84df75f6cb40571649d8292e53c4c1b7`, Core library data `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`; no Cargo
output was created. Unittest/suite/supervisor times are 637.066/638.932/641.180 seconds.
The [attempt report](docs/research/results/surface-batch-loan-returns-linux-20261118.json) preserves failed receipts and the separate
focused correction. Latest successful full evidence remains the 3108-method
batch below. A later substantive integration will receive the next full;
no full rerun is attributed to this test-only expectation adoption.

The accumulated resource/module/concurrency batch passes 3108 distinct methods,
with no failures, errors or skips at source `a1ac1f58da80f4394e5f783d95fe8a24a8216462`.
Tools remain `c5f1c6d55d20156bed1d9a04753ed6c3d0838321`; Core library data
retains `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`. All 3082 prior method IDs
remain, plus 26 new methods; 9324 exact lifecycle events cover 3108 unique IDs.
Unittest/suite/supervisor times are 548.751/550.958/552.849 seconds. No Cargo
output was created. The [batch report](docs/research/results/surface-batch-residents-linux-20261118.json) retains receipts and ledger SHA.
This is finite accumulated behavior evidence, not a performance or native proof.

The earlier accumulated collection/ownership batch passes 3082 distinct methods,
with no failures, errors or skips at source `bfabfe282f1708a3c8ba28d4f160870780ef6b62`.
Compiler tools remain at `1e85866d26c577c99f945b7b81ad7dda46ea2899`;
Core library data is separately pinned at `0bab1cd80c8860c4766ce2d6f73ef4b60191880a`.
All 9246 exact start/success/stop events cover unique method IDs. Unittest,
suite and supervised times are 469.453, 472.027 and 473.633 seconds.
The [batch report](docs/research/results/surface-batch-collections-linux-20261118.json) retains the ledger SHA and receipts. No Cargo
target was created. This finite accumulated regression does not establish
performance, native refinement or database parity. The earlier 3062-method
vector-access and older library-composition reports retain their original pins.

The earlier accumulated vector-access batch passes 3062 discovered
methods with no failures, errors or skips. The inspected run exits 0 at source
`3fe3de2a4ee13e1774c32064228b594dd51d5581` with unchanged tools
`eaae8c3bead5490412b44853fe00ba85f5272f95`. Its 9186 exact lifecycle events cover 3062 unique IDs;
unittest, suite and supervised times are 695.309, 697.993 and
702.386 seconds. The [batch report](docs/research/results/surface-batch-vector-access-linux-20261118.json) retains exact pins,
ledger SHA and receipt location. No Cargo target was created. This is finite
accumulated regression, not a native theorem, performance or database-parity result.

The earlier accumulated library-composition batch passes 3046 executions,
representing 3041 logical methods and five imported-fixture repeats, with no
failures, errors or skips. Suite and supervisor exit 0 at source
`04f625881f8bc513abef8d60d0b2f446fe211031` with unchanged tools
`6d25bb1f68620508b8f85dcde789173b8bc0b386` (667.402 supervised seconds).
Its 9138 lifecycle events and exact pins are in the [batch report](docs/research/results/surface-batch-library-composition-linux-20261118.json).
A later test-import cleanup at `b07aaedb7` removes only duplicate discovery;
57 affected focused methods pass, and collection now finds 3041 methods.
The full was not repeated for that test-only change. No Cargo output was created.

The earlier accumulated S026-S029 batch now passes3028 discovered tests,0 failures,
errors/skips at source `074cdd394bfd6538d37af829bbd14064b521c2a7` /
tools `7a4b6cc1755fe3646e842ed2a66f4a45448c571b`: actual suite/supervisor0,
9084 exact start/success/stop events for3028 unique IDs, unchanged tools,
597.925 unittest/604.773 supervised seconds. No Cargo target created. Ledger
SHA `2b826acc1a6013eb8b6d34582e84ae6b13e4b9649f4a3bb20763cc671c319c63`.
Receipts persist in
`.research-cache/evidence/surface-batch-compound-scopes-linux-20261118-local`;
Release retention pending. This fresh full does not imply native refinement,
performance, whole-agent token gains or database parity. The earlier3016 full
keeps its original separate pins/receipts.


### Superseded next-work note (completed by S-LIBRARY-039 through S-LIBRARY-044)

Continue the facade survey frontier within Surface ownership: the vector facade gains the remaining one-line forwarders (`swap`, `clear`, `truncate`, `is_empty`) against the existing Core vector procedures, then the bytes and search facades decide whether to adopt provider dependencies for their total query forwarders. Deque members beyond reserve (swap, remove, insert, rotate, clear, truncate and friends) follow the same shape after these.

### Earlier slices and broad regression

S-LIBRARY-022 strict Source forwarders remain separately qualified at their
[original pins](surface/tests/collections/retained-forwarders/QUALIFIED.md); wrapper/alias repetitions reuse S021 cases.

S-LIBRARY-021 private retained pairs remain separately qualified at their
[original pins](surface/tests/collections/retained-pair/QUALIFIED.md); its borrowed-actual exclusion changes only at exact S022 sites.

S033 record-payload consumers remain separately qualified at their
[original pins](surface/tests/resources/record-payload-consumers/QUALIFIED.md); Result-record caller headers remain excluded.

S032 private closed callers remain separately qualified at their
[original pins](surface/tests/resources/private-match-callers/QUALIFIED.md); old scalar resource callers stay unseeded.

S031 closed-copyable helper parameters remain separately qualified at their
[original pins](surface/tests/resources/copyable-helper-parameters/QUALIFIED.md); scalar defaults and explicit value-mode guards stay.

S030 pure aggregate results (#482), published4f5246410, keeps53 focus and352
expected runtime statuses/64 Reference/128 native/56maps/16histories/two configs,
32 retired ELFs757760 allocated bytes. Numeric default result purity/diagnostics
and old true-default fixtures retain their separate pins; no new full follows.

S029 outer count-body scopes (#481), published074cdd394, keep40 focused methods
and334 expected runtime statuses/64 Reference/128 native/56maps/16 histories,
16 retired ELFs430080 allocated bytes. Its outside/header/nested/while/default
boundaries remain; no general loop permission follows.

S028 modular scopes (#480) is published959521d5f: separate linked-Err cleanup
repair, corrected23 baseline/14 repair-focus, module build/corrected37 focus,
246 expected runtime statuses/32 Reference/64 native/48maps/two actual linked
inspections/eight inherited histories,16 retired ELFs405504 allocated bytes.
S027 standalone scopes (#479) is published1b89630a3: corrected47 focus,360 expected
statuses/64 Reference/128 native/64maps/16 histories,16 retired393216 bytes.
S026 ordered ordinary duties and earlier feature guides retain their exact pins.
Peer FFmpeg history through9e60115d7 is preserved; peer performance stays separate.

The earlier full passes3016 discovered tests,0 failures/errors/skips, suite/
supervisor0 and9048 exact lifecycle events at source
`84a5c7127a78f91476884c850093f29f6ec4be35` /
tools `474f4763efe7c404e46836884e429f6ead72893e` (717.114 supervised seconds).
Ledger SHA `6d763230c32642dd4b888dd10c0880b68062f089180fa565bd103326362887ec`.
It predates S026-S029; its receipts stay separately preserved.
## Export path correction

Relative provider paths now retain their target when Core output moves to another
directory. At `6b7743067`, build, 34 focused methods and five real Source/emit/Core
checks exit 0. Catalog identity and lexical symlink spelling are preserved;
there is no new language/ABI permission. The original regression failure and
[qualified receipt](docs/research/results/relative-provider-import-linux-20261118.json) remain separate.

The paired reader check exits 0 with 1084 reviewed paths and 28 candidate
examples. An earlier instruction-wording false positive is preserved; the
reference creation/disposal names are now spelled separately.
