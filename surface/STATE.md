# Resume Surface development

Continue autonomously on `main`; no owner pause. Read root/Surface `AGENTS.md`,
`.local/LOCAL_AGENTS.md` when present, and `active_work` in
[PROGRESS.json](PROGRESS.json). Root owns integration/compiler/specs; use small
Conventional Commits and independent full-flow checks. See
[checkpoint history](history/README.md) for retired chronology and exact Git pins.

## Active work: private one-owner wrapper integration

The local constructor and destructive unpack are implemented. Four independent Source histories passed eight Reference, sixteen pointer-ABI and sixteen value-ABI observations at `f4d13eec2`. The suite also exercised six static cases and two metadata-order faults. The metadata guards run before ownership transfers. Cleanup follows the owner from the child to the wrapper and back to the extracted child. Copyable records keep their snapshot behavior. [Qualification](tests/records/owned-wrappers/source-candidate/QUALIFIED.json) · [Retained Linux evidence](../docs/research/results/owned-wrapper-source-linux.json)

The first full Source run reported three failures in 2,081 tests. After the compatibility fix at `2c761a039`, a fresh run passed 2,082 at `f4d13eec2`. Earlier representation checks have their own [controls and evidence](tests/records/owned-wrappers/README.md). The paired language edition is D181/C192. Its Core interface review stays at `16c39a49d` with 814 paths.

Next, qualify a private helper that consumes a wrapper and returns a scalar or `Result`. The [frozen helper cases](tests/records/owned-wrappers/take-helpers/README.md) distinguish cleanup before and after unpack. Wrapper returns, public ABI transport, loops over wrappers and nested owners remain open. [SF-007 design](design/owned-wrappers.md) · [Issue 431](https://github.com/vive-code-lang/vive/issues/431)

The [November 14 checkpoint](https://github.com/vive-code-lang/vive/blob/47b9afd04/surface/STATE.md) preserves the predecessors, first failures and original tool receipts. Use [PROGRESS.json](PROGRESS.json) for subsequent changes.

## Delivered work: use the owning guides

| Slice | Current evidence and limits |
| --- | --- |
| #403 callable libraries | [Guide](tests/build/library/README.md); receiver `f5cc5a65a`:21 consumers/59 reused calls,118 expected statuses. Retained353 members. |
| #404 frozen providers | [Guide](tests/build/library-provider/README.md); receiver `85d1edac8`:13 consumers/171 reused calls,74 statuses. First failure retained; release262 members. |
| #405 native export groups | [Guide](tests/build/library-group/README.md); receiver `577307112`:22 manual histories/88 repeated calls,80 statuses,24 controls. Release171 members. |
| #406 provider groups | [Guide](tests/build/library-provider-group/README.md); receiver `e59a00ee8`:16 consumers/220 reused calls,99 statuses,15 controls. Release178 members. |
| S6 sharing/LTO | [Review](../docs/research/cross-root-native-sharing.md); identical-input O2 shrinks UTF-8 library18,984→15,024 bytes, Os grows14,888→15,200. Issue#407 retains complete-cost/dynamic obligations. Defaults unchanged. |
| #401/#402 UTF-8 | [Guide](tests/libraries/utf8/README.md); each gate103 commands,144Ref/288native plus8/16 controls, explicitly reused numerical cohorts. Imported retention has its own summary; no fresh target rerun. |
| #398 record/byte modules | [Guide](tests/records/byte-modules/README.md);24 reused histories,48Ref/96native,133 commands. Release233 members. |
| #399 counted Words | [Guide](tests/count-iteration/words/README.md);20 manual histories,40Ref/80native,98 commands. |
| Other records/bytes/collections/host/tooling | [Surface guide](README.md), [plan](PLAN.md), and named records in [PROGRESS.json](PROGRESS.json). Do not recreate delivered slices. |

These finite gates retain original/reused/informed distinctions, failures, source
pins and unknown prebuilt-tool provenance. They do not complete broad S0,
resource/concurrency/traversal, native refinement, minimum whole-agent2x or full
application/deployment parity. Preserve SSH among all resource profiles.

## Working and recovery details

- Fetch before landing; preserve peers' main commits and attribution. Stage only
  intended paths, inspect staged diff/sizes and every outgoing Conventional subject.
  No topic branches, force-push, peer resets or shared-HEAD changes during a guard.
- GitHub uses private `.local/github/gh`. Publish clean checkpoints with
  `.local/vive-discord/publish-checkpoint.py --request-id SHORT_ID`; broadcast each
  required push, read it back and mark the matching local queue row delivered.
  Read board updates at boundaries; private cursors/credentials stay local.
- Core tools are `core/.lake/build/bin/{vive,nativeC,declarations}`; pinned Lake:
  `.local/spec-tools/lean-4.19.0-linux/bin/lake`. The independent proof project uses
  Lean4.35. Core is mainly Jeff's responsibility; small integration fixes are allowed.
- D178/C189 paired specs include bounded field/resource composition; inspect current check receipts. Historical interface review lock
  `1f4112d80` /808 paths supersedes the historical review; tool receipts are separate. Generate both HTML
  editions through `scripts/specs.py`, never by editing generated HTML.
- Atlas currently serves D175 at **http://localhost:8791**. Port8787 belongs to another project:
  leave it alone. Reader/CSS/JS/artwork are unchanged; no new browser/full-WCAG claim.
- No owned Rust outputs. Shared active `core/.lake` was2.0GiB before the targeted
  dependency refresh; preserve it. Retire owned inactive native executables only
  after consumers finish. Required raw evidence belongs in verified private releases.
- Root `./vive` is the separate numeric control. `./surface/vive` is the bounded
  higher-level frontend connected to checked Core. Proposed language features and
  measured subset behavior remain distinct; keep improving beyond the2x target.

The earlier broad component attempt ended tool 143 without a completion summary.
It remains incomplete; the separate detached 2,004-test run passed with exit 0.
Its original receipt is retained with #422, rather than relabeled as a pass.
