# Project material and evidence storage

Keep maintained inputs and independent expectations in Git beside their owner. Preserve raw observations in a private Vive release when they are needed to inspect or replay a result; keep disposable output local.

| Material | Where it belongs |
| --- | --- |
| Source, generators, harnesses, independent expected outputs and licensed fixtures | Commit them beside the owning Core, Surface, stdlib, port or benchmark code. Keep frozen source fixtures, manual expectations and provider/tool bindings with the tests that verify them. |
| Designs, decisions and measurement summaries | Commit them with the module or study. Cross-layer research belongs in `docs/research/`. Put the conclusion of a benchmark run in `benchmarks/results/<run>/README.md` with the command, revisions, host, toolchain and what the clock measured. |
| Required generated deliverables | Track the paired spec HTML beside its Markdown, and approved brand sources, production imagery and licenses under `assets/brand/`. Keep preview renders and distribution bundles in ignored build output. |
| Raw observations needed to inspect or reproduce a result | Publish a versioned asset in a private `vive-code-lang/vive` GitHub Release. Examples include per-sample timings, actor transcripts, disassembly used in an analysis and the first failed attempt that explains a fix. List the asset in the [catalog](catalog.json). |
| Disposable or reusable local files | Use `/tmp/<task>/` for experiments and one-off outputs. Keep reusable baselines and local benchmark runs in `.research-cache/`, and builds in the tool's ignored output directory. Discard them when their users are finished. |
| Private machine state | Keep credentials in an OS secret store and private settings/history in a private location outside the repository, including its ignored directories. Do not symlink private files into the tree. Non-secret adapters may refer to external stores; exclude all private state from commits and release bundles. |

If a captured input exposes a compiler bug, commit a small reproducer and an independent expected result with the regression test. Archive the original capture if it explains the failure or is needed for replay.

When moving an existing file, check how it is read. A working-tree reader can open a restored asset at the same path. A reader using `git show REV:PATH` needs the original blob at that revision. Keep frozen plans byte-identical and retain tracked targets when their relative links must resolve in Git. Coordinate affected paths with the owners of active runs.

## Build and scratch cleanup

1. Before a substantial build, benchmark, download, or docs render, record the exact output and scratch paths, their owner, and the consuming check. Measure existing output with `du -xsh` and available space with `df -h` on the output and scratch volumes. On WSL, also check the Windows drive holding the distro's VHDX, usually `df -h /mnt/c`. Budget for peak growth, including downloads and extracted copies, and leave at least 20 GiB free on each known backing volume. If a large job will breach that reserve, reclaim idle task output or use a smaller check.
2. Use one task-owned scratch directory for related runs and retries. Save command, revision, exit status, and the minimal evidence needed for replay. Once those files have a verified retained home, remove redundant staging copies, generated executables, download archives, inactive previews, and obsolete build targets as each run finishes. Keep a reusable cache when a named upcoming check needs it. Measure its size and record when it can be retired.
3. At checkpoints, include scratch directories from failed and interrupted attempts. Confirm the actual consumer process has stopped and check for open files, executable paths, working directories, and command arguments before deleting exact owned paths. Preserve unfinished results and the only copy of required evidence. Review total task storage when it exceeds 5 GiB and report reclaimed bytes and retained caches at handoff.
4. Measure Linux and Windows free space separately after cleanup. Deleting Linux files can leave the Windows VHDX allocation unchanged. Coordinate any offline compaction separately from development, with active jobs saved and the distro shutdown explicitly authorized.

## Restore evidence

Run these commands from the repository root. Select the group needed by the reader.

```sh
python3 scripts/artifacts.py list
python3 scripts/artifacts.py restore benchmarks core
python3 scripts/artifacts.py restore research
python3 scripts/artifacts.py restore count-resource --from release
```

The helper fills missing files at their original repository-relative paths and leaves existing files in place. The default uses authenticated `gh`. Migrated groups with a `git_source` can also restore from that Git tree with `--from git`. Assets published directly from a run use the release route.

The Surface component, evidence and full test targets and the spec tools restore the required `research` group automatically. The optional `count-resource` group holds file-observer transcripts, captured copies of fixed inputs and the first failed cleanup attempt. Restore it separately to inspect that run. Running `restore` without a group restores all catalogued groups.

The recovered curated Opus R1 log is available with `python3 scripts/artifacts.py restore opus-r1-curated-log --from release` (5,922 bytes). See the [recovery record](../research/results/object-model/opus/log-recovery.json).

### Opt-in cached #316 evidence

New pattern-in-scope release evidence may use `restore_format: evidence-cache-v1`.
Its catalog `inventory` names an exact Git-maintained JSON file in
`docs/artifacts/inventories/`; its `directory` is a dedicated
`.research-cache/evidence/pattern-in-scope/<asset-id>` root. Neutral regular
archive members restore below that directory. The existing `.research-cache/`
exclusion suffices; do not add per-member ignore entries. Existing catalog
entries and their original paths/ignore inventories/Git fallback stay unchanged.

The inventory has format `vive-evidence-cache-inventory/1` and `files`, an array
of exact `{path, bytes, mode, sha256}` records. Modes are four octal digits;
byte counts are nonnegative integers and sum to catalog bytes. New entries are
release-only: `git_source` and `tracked_members` are not allowed. `--from auto`
requires release access and `--from git` refuses for this format.

Curate only completed, explicitly selected evidence and notices. Do not archive
the machine's `.local`, checkout/cache trees, credentials or configuration;
neutral filenames do not sanitize content. Retain original receipt bytes and
use explicit selected cache roots with readers that support relocated evidence.
The inventory is a saved-byte check, not execution authentication or admission.

Restore validates all archive paths/types/bytes/modes/hashes before publishing
files and never overwrites an existing cache file. A conflicting/unknown node
refuses. A publication failure may leave a verified partial prefix; a later
explicit restore revalidates matching files and fills only missing members.
No whole-asset atomicity, concurrent-writer or crash-durability promise follows.

After download/restore, compare the manifest and run the selected saved reader
before retiring the original evidence. This opt-in does not move or delete any
legacy payload or change a frozen reader/qualification.

## Publish new evidence

1. **Capture the run.** Start in a task directory or the runner's ignored output directory. Record the replay command, producing source and tool revisions, run conditions and outcome. For a partial run, say which stages completed.
2. **Publish the payload.** Give the run a distinct directory and archive the retained files with their repository-relative paths. Upload the tar archive to the private Vive release under an unused tag or asset name. Keep each published asset immutable. Publishing directly avoids leaving a copy in Git history.
3. **Register it in Git.** Choose a catalog group by its readers. Keep optional studies in separate groups so routine tests fetch only their inputs. Record `tag`, `asset` (filename), `directory` (restore root) and `bytes` (sum of member file sizes). In that directory’s `.gitignore`, start a section with `# TAG/ASSET`, list one exact `/path` relative to the directory per line, and close it with `# end`.
4. **Verify and share it.** Download the asset into a fresh directory and compare member paths and bytes with the original run. Exercise the relevant reader on the restored files before retiring the source copy. In the Git summary, link to the release or to the historical revision that contains the file. Give the group’s restore command to readers who need the file on disk. If an original capture is missing, identify the surviving evidence and record any rerun separately.

For new runs, `source_revision` identifies the producing checkout. Set `git_source` only when Git can supply the exact payloads at their recorded paths. List an archive member in `tracked_members` when a frozen consumer also needs that file tracked in Git.

## November 2026 audit

At `024f6d58d`, the current tree contained 15,250 files totaling 330,127,213
bytes. A self-contained pack of the 7,461 commits reachable from main occupied
257,471,706 bytes. The other published branch was already an ancestor of main.
The shared laptop object store was larger, at 482.55 MiB of packs across all
local refs and worktrees. That figure measures a different set of objects.

| Largest current-tree areas | MiB of file content |
| --- | ---: |
| Research results | 93.3 |
| Spec results | 35.1 |
| Benchmark studies, FFmpeg | 23.4 |
| November 2 benchmark history checkpoint | 18.8 |
| Social artwork | 14.1 |

Across main's history, blobs absent from its tip occupied 129.1 MiB in the
pack. Historical-only stdlib study blobs accounted for 27.8 MiB, old README
media for 23.3 MiB, old social artwork for 13.5 MiB and first-round mascot art
for 11.6 MiB. These figures attribute each unique object to one representative
Git path. A renamed or reused blob counts once. Pack delta sizes depend on how
Git chooses its bases.

The migration archived 1,089 current payloads totaling 136,503,161 bytes.
It removed 1,082 files (134,025,651 bytes) from the current tree. Seven receipts
remain tracked because frozen plans link to them and must reproduce byte for byte.
They cover Surface research receipts, benchmark samples, Core and FFmpeg
measurements, and retained study runs. Each downloaded member was compared
byte for byte with its original Git blob. The same release also provides
375 historical versions of archived payloads and retired stdlib samples (35,142,365 uncompressed bytes) in
`historical-samples.tar.gz`. Its `index.tsv` maps Git blob IDs to representative
paths. Use `git rev-parse REV:PATH` to identify a particular historical version.
[Evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)

At migration commit `6b31a6ce0`, tracked files totaled 196,245,571 bytes
versus 330,127,213 before. Packing just the objects needed for the tip's tree
took 69,720,400 bytes versus 117,374,513. Packing all reachable history took
260,510,707 bytes versus 257,471,706. These are measured Git packs, not a
GitHub storage billing or network-transfer measurement.

A separate laptop repack consolidated nine packs into two and reduced their
on-disk size from 432.07 MiB to 315.12 MiB. Git retained all 125,923 locally
stored object IDs, including unreachable objects.

The migration preserves existing commit IDs. Surface qualification reads
specific historical objects and validates the source revision recorded in each
receipt. Rewriting their ancestors would change those IDs. For a fresh
development checkout, `git clone --filter=blob:none` fetches the current
working files and lets Git fetch older contents when a replay asks for them.
