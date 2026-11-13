# Resume Surface development

Continue autonomously on `main`; no owner pause. Read root/Surface `AGENTS.md`,
`.local/LOCAL_AGENTS.md` when present, and `active_work` in
[PROGRESS.json](PROGRESS.json). Keep small Conventional Commits and real independent
behavior/full-flow checks. Coordinate shared HEAD and overlapping paths.

## Current checkpoint: standalone record/byte composition (#396)

Implementation `52ac124cb`, frozen Source/24 manual histories `5a5bf724a`.
Existing copyable scalar/Bool-leaf records now compose with explicit incoming
Bytes roots in one all-Source standalone module. Header snapshots survive later
backing writes and callee record-parameter replacement. Nested records, narrow
and Bool guards, windows, count-prefix traps and Source-only record outcomes
retain their contracts. Multi-module mutable records, prototypes/forwarding,
operations, resources, host/Words and borrowed fields receive no new permission.
Public record/native export still rejects S_ENTRY; scalar ABI is unchanged.

First actual runtime exits 0/report passes: 24 manual histories, 133 commands
(131 zero and two intentional S_ENTRY refusals), 48 Reference / 96 native across
both normal modes/GCC O0/O3. All 32 ELF retired: 502,496 logical / 524,288
allocated bytes. No Rust. Sixty-one focused methods pass normal/-O; 81 units
pass. Paired D152/C163 generation and check pass, no Core source/operation/ABI
or reviewed-lock change. No qualification/HEAD guard remains.

Preserve initial Source failures separately: the full raw fixture hit unsupported
syntax before the capability check; a minimal raw actor now reaches S_VIEW.
Historical S13 unused-record refusal is intentionally adopted for this extension.
S09 import-only refusal was already stale, proven admitted at exact pre-change
base `5a5bf724a`; its adoption belongs to earlier S-MODULE-010. Original CASES
is unchanged. Baseline helper process exits 0 with explicit admitted/rejected
records; original inline argv was not independently saved. No extra runtime
history or constructor first-failing-field proof follows.

Producing base `5a5bf724a` plus captured compiler/fixtures and prebuilt Core tools
is not clean-commit or fresh-Core qualification. Runtime raw:
`/tmp/vive-byte-records-runtime-396-1113`; Source/spec/baseline receipts use
`/tmp/vive-byte-records-396-*`. Evidence retained at `4e77b359a`: 209 exact release members restore/inspect at
exit 0. All 55 captured identities match implementation bytes; original failures
and adoption/baseline limits remain. No target rerun or active delegate edits.
Next continue bounded library/resource composition and complete source-cost
controls. Broader native, production, deployment and whole-agent minimum 2×
gates remain open; do not equate this value bridge with resource ownership.

### Ordinary std.search (#395)

Delivered `0f07c72da`, frozen `0db93fa4d`, retained `7dc2a5994` (113 files).
First actual run: 57 commands, 112 Reference / 224 native, with sixteen reused
literal histories/their scalar projections and eight new manual windows.
Four separate real C consumer controls pass; all sixteen libraries retired.
Sortedness remains a caller precondition. Verified restore/reader exits 0.
No new compiler/Core/ABI, speed/size or whole-agent claim.

### Readonly Words module capability (#394)

Delivered `59a6485a9`, structural extraction `7e8433d25`, frozen `e69ef6263`.
Fourteen manual histories pass 28 Reference / 56 native in 75 successful commands;
42 focused normal/-O and 81 unit methods pass. All sixteen ELF retired. Complete
original/Linked authority, readonly roots, canonical visibility and checked
relative frames remain; provider/forwarding profiles and count/Words exclusion
are unchanged. Retained `3af414905`: 165 files restore/inspect at exit 0, with
original syntax/forwarding/metadata failures preserved. D151/C162 and reviewed
Core lock `48ee9ea17` / 807 paths remain; no Core source or ABI change. Issue closed.

## Delivered dependencies

- #392 byte module DAGs: `004915250`; public edits `0850cf57e`. Original nineteen
  histories pass 38 Reference / 76 native. Eight tool events and six separate
  edits pass 12/24. Retained packets `179abc62e` (377 files) and `6cf2c7ab6`
  (149 files) restore and inspect with actual exit 0. Issue closed.
- #393 ordinary std.le: `ecc30be66`, freeze `c4278b522`; 55 histories pass
  110 Reference / 220 native, 61 commands. Twenty owned libraries retired.
  Retained `369ad6587` (104 files), verified restore/reader 0. Issue closed.
- #391 composed document keys: guide `90a199d37`, compact receipts `622f88684`.
  Production standalone passes 56 Reference / 112 native over 28 reused literals.
  Actual Linux Rust/Cargo 1.98 stock/Core/inline/shared routes each pass the same
  26 Rust tests, with unchanged compiler inputs and separate prebuilt Core tools.
  All owned Cargo outputs cleaned: 1,310,523,392 allocated bytes recovered;
  original missing-marker refusal 101 and final verified clean 0 are retained.
  The 40-file release restores/inspects with exit 0; original TemporaryDirectory
  source/generated trees were removed. No full database parity/performance claim.
- #389 full-word counts, #390 std.be and #386 ordered-copy lowering are delivered.
  Owning guides preserve original/reused/informed histories and negative clocks;
  code-size growth/short-copy regression remain explicit. Do not recreate them.

## Tools and publication

Root `./vive` is the separate numeric control; `./surface/vive` is the connected
bounded frontend. Core executables live in `core/.lake/build/bin/`; Core Lake 4.19
is `.local/spec-tools/lean-4.19.0-linux/bin/lake`. The independent proof toolchain
is 4.35. Reviewed Core lock remains `48ee9ea17` / 807 paths; captured tools retain their
own actual build identity. No speculative source-lock refresh.

`.local/github/gh` is authenticated. Fetch and inspect all outgoing subjects before
publishing; use `.local/vive-discord/publish-checkpoint.py` on a clean checkpoint,
then send/read the mandatory board notice and mark its matching queue row.
Never force-push or commit private config. Check REST board history at work
boundaries; no new Gateway listener or unsupported live-monitoring promise.

Paired specs generate through `scripts/specs.py --write`, then `--check`.
D152 is served at http://localhost:8787/surface/spec/SPEC.html and its Core route.
Latest static atlas check passes 982 HTML pages / 171,428 local links and selected
palette contrasts; this is not a new browser/full-WCAG audit. Reader assets and
Golden Swing/Butter & Ink identity are unchanged.

Whole-agent minimum 2×, broader resources/concurrency/traversal, native refinement,
production compiler guarantees and complete application parity remain open.
