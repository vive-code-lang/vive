# Joined scalar control qualification

## Replay guard refresh

Receiver `9f1ed0c92` inventories the actual `HostReference.lean` imports,
guards the executable used by `surface/vive`, and includes the local
`ViveSourceIO` native dependency in its integrity checks. Source, cases
and the reader's frozen bytes match the original qualification.

A control applied the refreshed receiver to historical Core `86380d1e8`
using the available prebuilt tools. All 52 commands exited 0, yielding 16
Reference and 36 native observations. Withholding the native library while
leaving its Lean artifact available caused an exit 1 before any command.
Current `main` also exited 1 before execution because the local prebuilt
cache lacks 13 required Lean artifacts. The original stale-helper refusal
and both dependency failures are preserved in the
[retained reports](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-joined-control-guards-20261124.tar.gz).

```sh
python3 scripts/artifacts.py restore surface-joined-control-guards --from release
```

See the [receiver migration checkpoint](../REPLAY-GUARDS.md) for the
subsequent HostReference batch and separate word-frame replay.

## Original qualification

The frozen eight post-join control contexts pass at `61a25ae6dfc8ebd1409a494bca1980ff239a84d2` (implementation `46b1b55f7`): **16 Reference and 36 native observations**, with all 52 captured commands exiting0. The receiver and its supervisor both saved actual exit 0. Inline/shared routes each exercise pointer exports and an actual generated value-root SDK at O2. The 36 native observations include 32 ordinary calls and four separately injected Linux pthread-create EAGAIN refusals; they are repeated observations, not 36 independent histories.

Asymmetric branches return 19/13; zero count/while return 5; continue+break returns 26; while continue returns 9; early return yields 22; the post-join guard traps with pointer sentinels/value-root zeros preserved. Native launch refusal remains represented Err0 [1,0], without serial fallback or claimed Reference refusal injection. The Linux actor observes one start/entry/return/join on ordinary calls and an attempted EAGAIN with none of those events on refused calls. It does not count independent foreground calls or Source tail steps.

All 20 focused Source methods pass normal and optimized Python. The separate stable full Source suite at61a25ae6d passes2773 tests/517.840s, actual test exit0 and detached completion record0 with unchanged HEAD. This precedes the scalar-prelude extension. The prospective continue-selector fault is **UNRUN**; no admission or mutation-discrimination claim follows. Core tool association remains UNKNOWN for the captured prebuilt executables; the receiver performed no rebuild/repair and passed closing Source/tool/compiled-Lean byte guards.

Six owned ELF outputs were retired after consumers: 98,560 logical bytes / 114,688 allocated bytes; their exact inventory remains in the report and all six paths are absent. Headers, SDK metadata and receipts remain. No Rust outputs were created. Raw local evidence is `/tmp/vive-joined-control-qualified-20261115/report.json` and sibling supervisor log/exit; durable release retention is pending. See [QUALIFIED.json](QUALIFIED.json) for hashes, cohorts and limits. No public task ABI, broader resource concurrency, performance or native theorem is claimed.
