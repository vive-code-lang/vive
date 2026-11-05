# Retained execution evidence

Large raw measurements and qualification receipts live in private GitHub Release
assets in `vive-code-lang/vive`. Anyone who can read the repository can use its
release assets. Git holds the experiment source, fixtures, bindings, summaries
and [asset catalog](catalog.json).

```sh
python3 scripts/artifacts.py list
python3 scripts/artifacts.py restore benchmarks core
python3 scripts/artifacts.py restore research
```

The optional `count-resource` group retains the independently tested file
observer's transcripts, fixed literal inputs and first failed cleanup attempt.
It uses release-only assets and is separate from mandatory research hydration:
`python3 scripts/artifacts.py restore count-resource --from release`.

Restoration recreates the original repository-relative files. Existing files
are left in place. Each directory’s `.gitignore` lists the paths restored for its assets. The
catalog identifies any additional archive members still tracked in Git. With no group arguments, `restore`
hydrates all catalogued groups. The Surface component, evidence and full test
targets and the spec tools restore their research inputs automatically. Use
the group command before invoking a historical script directly.

The default download uses authenticated `gh`. For migrated files, an existing
Git checkout can also recover the exact data from the catalog's original
revision. Use `--from release` or `--from git` to select the transport. New
evidence published directly as release assets needs only the release route.

## Publish new evidence

1. Generate the raw data outside the tracked tree. Keep the workload, relevant
   source revision, toolchain, machine, run conditions and compact findings in
   the project. Keep executable test fixtures and source contracts in Git.
2. Give each run a distinct logical directory. Group related raw files into a
   tar archive with repository-relative member names. Publish it under a new release tag or a new asset name in this private
   repository. Give the release the code revision and a description of the run.
3. Download the asset and compare its contents with the original run. Add a
   catalog entry and the matching inventory section in its directory's
   `.gitignore`. Record `git_source` only if the payload itself exists in that
   Git tree. Keep published assets immutable so old reports stay reproducible.
4. Link the release from the results summary. For a protocol that explicitly
   qualifies a Git blob or ancestry, retain its bound revision and validate its
   reader before changing the storage of new inputs.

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
