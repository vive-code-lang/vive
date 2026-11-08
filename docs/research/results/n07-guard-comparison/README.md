# N07 freshness guard measurements

Moving 289 optional receipts outside the checkout reduced the median paired time of the original final guard by **15.7 ms on the Linux producer** and **52.2 ms on the Mac control**. Both layouts kept the selected source, provider, installation, declaration executable and owner record fixed. The snapshot experiment exposed a separate correctness difference on both machines. A write through an existing shared mapping changed the live owner bytes without changing any of the six observed identity fields.

| CPU and role | Optional receipts | ELF/owner check | Final guard (ms) | Git status (ms) | Peak process RSS (MiB) | Artifact enrollment (ms) | Terminal byte check (ms) |
|---|---|---|---:|---:|---:|---:|---:|
| Core Ultra 9 185H, Linux producer | Inside | Full bytes | 93.5 | 56.2 | 22.3 | 23.9 | 24.0 |
| Core Ultra 9 185H, Linux producer | Outside | Full bytes | 77.5 | 39.5 | 22.3 | 23.8 | 24.1 |
| Core Ultra 9 185H, Linux producer | Inside | Snapshot + live metadata | 70.1 | 56.3 | 92.6 | 53.6 | 23.9 |
| Core Ultra 9 185H, Linux producer | Outside | Snapshot + live metadata | 54.4 | 40.9 | 92.6 | 55.1 | 23.6 |
| M5 Max, macOS control | Inside | Full bytes | 263.1 | 201.9 | 30.8 | 16.9 | 16.6 |
| M5 Max, macOS control | Outside | Full bytes | 204.5 | 146.1 | 30.4 | 16.5 | 16.6 |
| M5 Max, macOS control | Inside | Snapshot + live metadata | 242.5 | 198.2 | 99.5 | 21.6 | 16.7 |
| M5 Max, macOS control | Outside | Snapshot + live metadata | 187.6 | 144.0 | 100.3 | 21.5 | 16.4 |

Each cell is the median of 24 fresh processes in counterbalanced blocks. The final guard clock includes its two Git commands, filesystem checks and report save. Git status is the `--porcelain --untracked-files=all` subprocess. The table reports enrollment and terminal reads separately. Peak RSS covers the process lifetime, including enrollment, warm-up and terminal reads. Both hosts retained all 96 native meter records. [Frozen protocol](../../n07-guard-comparison.md) · [Runner and commands](../../qualification_guard/README.md)

With full live reads, the interquartile ranges of the paired placement savings were 12.4–19.3 ms on Linux and 38.9–65.6 ms on macOS. The 91,860,076 optional bytes covered 52 parent directories, seven of which appeared only in the inside layout. An untimed Mac Git trace after measurement counted 17,853 paths inside and 17,557 outside, a reduction of exactly 289 files and seven directories. Linux used Git 2.47.0 with the repository untracked cache enabled. The Mac used Apple Git 2.54.0 with no explicit `core.untrackedCache` setting reported. Host differences include the interpreter, OS, Git and filesystem.

With receipts outside, the weaker intermediate check saved a median paired 23.3 ms on Linux (IQR 20.2–28.9) and 10.5 ms on macOS (IQR 3.3–23.0). It retained 37,946,292 bytes of immutable ELF/owner data and reused their original digests after checking live metadata. Each full Linux guard read 40,233,900 logical bytes and each snapshot guard read 2,287,608. The corresponding Mac counts were 58,223,484 and 20,277,192. The difference between machines comes entirely from the 14,384-byte producer interpreter and the 18,003,968-byte Mac control interpreter. These are process-level logical reads. Physical storage traffic was unmeasured.

## What the guards caught

Each host ran 16 outside and 15 inside mutation cases with fresh recovery. Changing tracked helpers or embedded Core sources, adding an unknown source/header, staging `MM` or `AD`, changing an observed ignored namespace, retargeting an equal-byte provider, changing the captured bootstrap, replacing the ELF at a new inode, and editing the owner record produced the frozen refusals. An unselected ignored Core product and an outside-only optional receipt had the specified clean verdicts. The paired index cases had a clean `git diff --quiet HEAD --` despite the dirty index. Check the exact paths, porcelain outputs and first refusal in each host's `controls.json`.

In the real mapping control, each host dirtied an owner-record page before enrollment, restored the expected bytes, then changed one byte through that same mapping. Device, inode, size, mtime, ctime and mode stayed identical in both layouts. The original guard refused immediately. The snapshot guard accepted at that boundary, and its terminal full read refused. The checker's separate injected constant-stamp control is recorded independently. Eventual detection cannot satisfy a requirement for correct live bytes at each intermediate boundary. The captured worker's own admission is a distinct operation. This study launched zero workers or declaration queries.

## Replay scope

The measured checkout was the original N07 producer `80e823dde`, with 15,260 materialized tracked paths, fresh filesystem identities and the reviewed study source `3ae44d491`. The historical evidence records thirteen successful guards. We timed the fully populated final guard. Each call checked 106 distinct regular paths across 123 reader visits. Both modes used the same 21 regular input paths outside the checkout, comprising twelve case/request files, eight saved stdout/stderr files and the interpreter. The outside case directories and two symlinks, interpreter alias, private report writes, study code and state metadata are named separately. Git uses the linked worktree's administrative files, common object store and host configuration. The Linux packet retains a separate 9,172,922-byte untimed filesystem trace, including the Git configuration and ignore-file lookups and loader/library accesses. The Mac packet records program-domain reads and runtime origins. The outside receipt store supplies preparation or placement data, with zero optional receipt content reads by the measured guard.

The Linux run used the qualified CPython 3.12.7 image on WSL2 and task-local GNU time 1.9. Its retained manifest identifies `f46992143` as the integration that produced the evidence and distinguishes Root's post-run exit-code attestation from raw outer streams and per-sample native reports. The Mac ran a separate control interpreter. Its first preparation exposed symlink mode 0700 under the task umask; the runner stages the required 0777 mode. A concurrent preflight exposed a shared temporary report; the reviewed runner gives each guard instance a private report directory. Those preflights precede the formal samples. A source-bundle handoff overlapped the beginning of the Mac measurement. The study established no compiler speed, worker latency or policy change. [Issue #317](https://github.com/vive-code-lang/vive/issues/317)

Restore both inventories and reproduce the cell medians, quartiles and paired differences with standard Python.

```sh
python3 scripts/artifacts.py restore qualification-guard-n07 --from release
base=.research-cache/evidence/pattern-in-scope
python3 -I -S -B docs/research/results/n07-guard-comparison/summarize.py "$base/n07-guard-linux-producer-20261108-0305"
python3 -I -S -B docs/research/results/n07-guard-comparison/summarize.py "$base/n07-guard-m5-control-20261108-0259"
```

The standard restore verified all 123 producer files and 112 Mac files. The standalone reader reproduced all 192 sample and meter associations in ordinary and optimized Python. [Linux evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/n07-guard-linux-producer-20261108-0305.tar.gz) · [Mac evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/n07-guard-m5-control-20261108-0259.tar.gz)
