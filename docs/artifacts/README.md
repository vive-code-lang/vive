# Project material and evidence storage

To replay a study, start with its README. It should identify the producing revision, the catalog group containing its raw files, and the command that reads them. [Restore evidence](#restore-evidence) puts those files where the reader expects them. For a new run, [choose where the material belongs](#choose-where-material-belongs) before [publishing it](#publish-new-evidence).

## Restore evidence

Run the [restore helper](../../scripts/artifacts.py) from the repository root. `list` reads the [catalog](catalog.json) locally. It prints the group, archive name, total uncompressed file size and release tag for each asset. Pass the **group name** to `restore`. One group can contain several archives.

To inspect the original Core algorithm timings, restore the `core` group from its recorded Git tree.

```sh
python3 scripts/artifacts.py list core
python3 scripts/artifacts.py restore core --from git
head -n 1 core/bench/algorithms/results/28faa9d/timings.tsv
```

On a fresh checkout, the helper prints `Restored 142 core files`. The TSV header includes `case`, `repeats` and `elapsed_ns`. A successful retry is silent when all the requested files are present. Use the study's harness to take new measurements.

Use the [historical Vive catalog](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/docs/artifacts/README.md) at that revision to restore media research receipts. DefraDB maintains its own catalog. [DefraDB evidence](https://github.com/vive-code-lang/defradb/blob/main/docs/artifacts/README.md)

| Source option | How the helper obtains missing files |
| --- | --- |
| `--from auto` (default) | Tries the Vive release using the GitHub CLI (`gh`). If the download fails or `gh` is unavailable, it can use the Git tree named by the asset's `git_source`. |
| `--from release` | Uses `gh release download` to get the named asset from `vive-code-lang/vive`. Set up `gh` with `gh auth login` if needed. |
| `--from git` | Reads the tree at `git_source`, fetching that revision from `origin` if needed. A `source_revision` identifies provenance. Only `git_source` supplies this restore route. |

Use `python3 scripts/artifacts.py list` to find groups. Select several with `python3 scripts/artifacts.py restore benchmarks core`. Omitting the group from `restore` requests the entire catalog, including release-only assets.

A Git restore writes a temporary uncompressed tar file for each asset with missing files. Allow space for the largest selected asset plus tar headers in the temporary directory and for the missing files in the checkout.

`make test-surface-component`, `make test-surface-evidence` and `make test-surface` restore the `research` group as part of the check. The separate `count-resource` group includes file-observer transcripts, fixed inputs and the first failed cleanup attempt. To inspect those records, run `python3 scripts/artifacts.py restore count-resource --from release`. [Surface test targets](../../Makefile) · [Historical specification checks](../spec/README.md#normal-commands)

### Find the restored files

Look up the asset's `directory` in the catalog. For an asset without `restore_format`, the `.gitignore` section headed `# TAG/ASSET` in that directory lists its paths relative to the directory. The helper checks the archive member names against the inventory and fills missing paths. If a file already exists, the helper keeps it without comparing its contents. Use a clean destination when checking a published copy against the original.

For `restore_format: evidence-cache-v1`, the catalog links to a JSON inventory and a dedicated directory under `.research-cache/evidence/pattern-in-scope/`. Resolve each inventory path **relative to that directory**. For example, the recovered Opus R1 group contains a 5,922-byte curated log alongside its license and notice. [Inventory](inventories/opus-r1-curated-log.json) · [Recovery record](../research/results/object-model/opus/log-recovery.json)

```sh
python3 scripts/artifacts.py restore opus-r1-curated-log --from release
root=.research-cache/evidence/pattern-in-scope/opus-r1-curated-log-20261115
wc -c "$root/experiments/round2/r1_footprint/raw/run.log"
```

The cache helper checks existing files and rejects unexpected paths or mismatches. It validates the full downloaded archive before installing missing files one at a time. An interrupted installation can leave a partial set. Retry to validate the files already installed and fill the gaps. Run one restore at a time for a given destination. Use the study's reader to check the meaning of the saved records.

## Choose where material belongs

| What needs to survive? | Where to put it |
| --- | --- |
| Inputs for building or testing Vive | Commit source, generators, harnesses, independent expected outputs, licensed fixtures and provider/tool bindings beside the owning module. For a compiler bug, commit a small reproducer with an independent expected result. |
| The explanation of a design or result | Keep it with the module or study. Put cross-layer investigations in the [research index](../research/README.md). Put a benchmark conclusion in `benchmarks/results/<run>/README.md` with the command, revisions, host, toolchain and timing boundary. |
| A generated file that readers use directly | Track the paired spec HTML beside its Markdown. Track approved brand sources, production imagery and licenses under `assets/brand/`. Use ignored build directories for previews and distribution bundles. |
| Raw observations needed for inspection or replay | Publish the files cleared for public distribution as an immutable release asset and register it in the catalog. Examples include per-sample timings, actor transcripts, disassembly and the original failure behind a regression test. |
| Local output | Use `/tmp/<task>/` for scratch, `.research-cache/` for reusable baselines and benchmark runs, and the tool's ignored output directory for builds. Follow [build and scratch cleanup](#build-and-scratch-cleanup). |

Anyone can download Vive's evidence assets directly from GitHub without signing in. Older receipts describe the repository's visibility at the time of capture. Review the contents of each file before uploading it, including transcripts and files given neutral names. Keep restricted originals in private storage outside the checkout and identify their access requirements in the study summary. [Evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)

Treat the entire checkout, including ignored files, as publishable. Store credentials in an OS secret store. Keep private transport settings and coordination history outside the tree. Local adapters can refer to environment-variable names or external secret stores. Exclude resolved secrets, private files and symlinks to private files from the checkout, commits, bundles and releases.

Before moving a file, trace how each reader opens it. A working-tree path can be restored on demand. A reader using `git show REV:PATH` requires the original Git blob at that revision. Keep frozen plans byte-identical and keep their relative link targets tracked when those links must resolve in Git. Coordinate moves with owners of active runs. The [November migration](#november-2026-audit) and [auxiliary source checkpoint](checkpoints/auxiliary-20261117.md) record earlier placement decisions.

## Publish new evidence

1. **Capture the run.** In task-owned scratch, save the command, producing source and tool revisions, conditions, exit status and results. Identify which stages completed in a partial run. Preserve the original receipt and identify any rerun separately.
2. **Choose a layout by following the reader.** If it opens a fixed repository path, archive files under their full repository-relative paths. If it accepts a cache root, use the [dedicated cache format](#opt-in-cached-316-evidence). Include applicable [licenses and notices](../licensing.md).
3. **Upload the selected files.** Create a tar archive of the publishable files and upload it to a Vive release under an unused tag or asset name. Keep each published asset immutable. Keep optional studies in separate groups so routine checks fetch just their inputs.
4. **Register the archive.** Add an entry to the [catalog](catalog.json) with `tag`, `asset` (filename), `directory` (restore root), `bytes` (sum of member sizes) and `source_revision` (producing checkout). For fixed paths, add a `.gitignore` section in `directory` beginning with `# TAG/ASSET` and ending with `# end`. List one exact `/path` relative to `directory` per line. Put additional members that must stay tracked in `tracked_members`, using full repository-relative paths. Set `git_source` only when that Git tree can supply the exact archived payloads.
5. **Replay the published copy.** In a clean checkout containing the catalog change, run `python3 scripts/artifacts.py restore GROUP --from release` with the new group name. Compare paths and bytes with the original run and exercise its reader. Add the release link, restore command and reader command to the study summary before retiring the source copy. A [package admission study](../../benchmarks/results/2026-12-02-checked-composition/README.md#saved-inputs) shows how to document the saved inputs.

### Opt-in cached #316 evidence

The cache format introduced for the pattern-in-scope study is also used by other groups. Choose it for curated files whose reader accepts a relocated evidence root. Set `restore_format` to `evidence-cache-v1` and `directory` to `.research-cache/evidence/pattern-in-scope/<asset-id>`. Set `inventory` to a maintained JSON file directly under `docs/artifacts/inventories/`. The existing `.research-cache/` ignore rule covers the whole destination. Cache assets are release-only and omit `git_source` and `tracked_members`.

The [Opus inventory](inventories/opus-r1-curated-log.json) illustrates the schema. Set `format` to `vive-evidence-cache-inventory/1`. Each entry in `files` records a relative `path`, an integer `bytes`, a four-digit octal `mode` and the saved file's `sha256`. The byte counts must sum to the catalog total. Include only regular files under those relative names in the archive. Exclude local configuration and checkout/cache trees. The inventory describes the saved bytes. The original receipts and the study's reader establish what was observed.

## Build and scratch cleanup

1. **Before a substantial job**, identify the output and scratch paths, their owner and the check that will use them. Measure existing output with `du -xsh` and free space with `df -h` on both volumes. On WSL, also measure the Windows drive holding the distro's VHDX, usually with `df -h /mnt/c`. Budget for downloads and extracted copies together. Leave at least 20 GiB free on each known backing volume. Reclaim idle output or use a smaller check if the job would breach that reserve.
2. **During the run**, use one task-owned scratch directory for retries. Preserve the command, revision, exit status and evidence needed for replay. Once their retained copy is verified, remove redundant staging files, executables, archives, inactive previews and obsolete build targets. For a cache needed by an upcoming check, record its size, the check and when it can be retired.
3. **At each checkpoint**, include failed and interrupted attempts. Before deleting an owned path, confirm its consumer has stopped. Check open files, executable paths, working directories and command arguments. Preserve unfinished results and the only copy of required evidence. Review total task storage if it exceeds 5 GiB. Report reclaimed bytes and retained caches at handoff.
4. **After cleanup on WSL**, measure Linux and Windows free space separately. The VHDX can retain its allocation after file deletion. Coordinate offline compaction separately, after saving active jobs and obtaining explicit authorization to shut down the distro.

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
